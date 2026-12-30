/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Group.Submonoid.Operations
import Mathlib

/-! # Simultaneous reduction at five and seven -/

namespace MetaMathlibExt
open Matrix Finset
private local instance discSixPrimeFive : Fact (Nat.Prime 5) :=
  ⟨by decide⟩

private local instance discSixPrimeSeven : Fact (Nat.Prime 7) :=
  ⟨by decide⟩

private abbrev V :=
  Fin 4 → ℤ

private abbrev M (p : ℕ) :=
  Matrix (Fin 2) (Fin 2) (ZMod p)

private abbrev B :=
  QuaternionAlgebra ℚ (-1) 0 3

private def emb (x : V) : B :=
  ⟨x 0 + (x 3 : ℚ) / 2, x 1 + (x 3 : ℚ) / 2, x 2 + (x 3 : ℚ) / 2, (x 3 : ℚ) / 2⟩

private def cm (x y : V) : V :=
  ![(x 0) * (y 0) - (x 1) * (y 1) - (x 1) * (y 2) - (x 1) * (y 3) + (x 2) * (y 1) +
            3 * (x 2) * (y 2) +
          2 * (x 2) * (y 3) +
        (x 3) * (y 2) +
      (x 3) * (y 3),
    (x 0) * (y 1) + (x 1) * (y 0) - (x 1) * (y 2) + (x 2) * (y 1) - (x 2) * (y 3) +
        (x 3) * (y 1) +
      (x 3) * (y 2),
    (x 0) * (y 2) - (x 1) * (y 2) - (x 1) * (y 3) + (x 2) * (y 0) + (x 2) * (y 1) +
        (x 2) * (y 3) +
      (x 3) * (y 1),
    (x 0) * (y 3) + 2 * (x 1) * (y 2) + (x 1) * (y 3) - 2 * (x 2) * (y 1) - (x 2) * (y 3) +
            (x 3) * (y 0) -
          (x 3) * (y 1) +
        (x 3) * (y 2) +
      (x 3) * (y 3)]

private def N (x : V) : ℤ :=
  (x 0) ^ 2 + (x 0) * (x 3) + (x 1) ^ 2 + (x 1) * (x 3) - 3 * (x 2) ^ 2 - 3 * (x 2) * (x 3) -
    (x 3) ^ 2

private theorem embMul (x y : V) : emb (cm x y) = emb x * emb y := by
  apply QuaternionAlgebra.ext <;> simp [emb, cm, QuaternionAlgebra.mk_mul_mk] <;> ring

private theorem normMul (x y : V) : N (cm x y) = N x * N y := by simp [N, cm]; ring

private def red5 (x : V) : M 5 :=
  !![(x 0 : ZMod 5) + 2 * (x 2 : ZMod 5) + 3 * (x 3 : ZMod 5),
      -(x 1 : ZMod 5) + 2 * (x 2 : ZMod 5) + 4 * (x 3 : ZMod 5);
    (x 1 : ZMod 5) + 2 * (x 2 : ZMod 5),
      (x 0 : ZMod 5) - 2 * (x 2 : ZMod 5) + 3 * (x 3 : ZMod 5)]

private theorem mul5 (x y : V) : red5 (cm x y) = red5 x * red5 y := by
  have h : (5 : ZMod 5) = 0 := by decide
  ext i j; fin_cases i <;> fin_cases j <;> simp [red5, cm]
  · linear_combination
      ((x 1 : ZMod 5) * (y 2 : ZMod 5) - (x 2 : ZMod 5) * (y 1 : ZMod 5) -
                  (x 2 : ZMod 5) * (y 2 : ZMod 5) -
                (x 2 : ZMod 5) * (y 3 : ZMod 5) -
              (x 3 : ZMod 5) * (y 1 : ZMod 5) -
            2 * (x 3 : ZMod 5) * (y 2 : ZMod 5) -
          (x 3 : ZMod 5) * (y 3 : ZMod 5)) *
        h
  · linear_combination
      ((x 1 : ZMod 5) * (y 2 : ZMod 5) + (x 1 : ZMod 5) * (y 3 : ZMod 5) -
                (x 2 : ZMod 5) * (y 1 : ZMod 5) -
              3 * (x 2 : ZMod 5) * (y 3 : ZMod 5) +
            (x 3 : ZMod 5) * (y 2 : ZMod 5) -
          4 * (x 3 : ZMod 5) * (y 3 : ZMod 5)) *
        h
  · linear_combination
      (-(x 1 : ZMod 5) * (y 2 : ZMod 5) - (x 1 : ZMod 5) * (y 3 : ZMod 5) +
              (x 2 : ZMod 5) * (y 1 : ZMod 5) -
            (x 2 : ZMod 5) * (y 3 : ZMod 5) -
          (x 3 : ZMod 5) * (y 2 : ZMod 5)) *
        h
  · linear_combination
      ((x 1 : ZMod 5) * (y 2 : ZMod 5) - (x 2 : ZMod 5) * (y 1 : ZMod 5) -
                  (x 2 : ZMod 5) * (y 2 : ZMod 5) -
                (x 2 : ZMod 5) * (y 3 : ZMod 5) -
              (x 3 : ZMod 5) * (y 1 : ZMod 5) +
            2 * (x 3 : ZMod 5) * (y 2 : ZMod 5) -
          (x 3 : ZMod 5) * (y 3 : ZMod 5)) *
        h

private theorem det5 (x : V) : (red5 x).det = (N x : ZMod 5) := by
  have h : (5 : ZMod 5) = 0 := by decide
  simp [red5, N, det_fin_two];
  linear_combination
    ((x 0 : ZMod 5) * (x 3 : ZMod 5) - (x 1 : ZMod 5) * (x 3 : ZMod 5) - (x 2 : ZMod 5) ^ 2 -
          (x 2 : ZMod 5) * (x 3 : ZMod 5) +
        2 * (x 3 : ZMod 5) ^ 2) *
      h

private def red7 (x : V) : M 7 :=
  !![(x 0 : ZMod 7) + (x 2 : ZMod 7) + 3 * (x 3 : ZMod 7),
      -(x 1 : ZMod 7) + 3 * (x 2 : ZMod 7) + 5 * (x 3 : ZMod 7);
    (x 1 : ZMod 7) + 3 * (x 2 : ZMod 7) + 6 * (x 3 : ZMod 7),
      (x 0 : ZMod 7) - (x 2 : ZMod 7) + 5 * (x 3 : ZMod 7)]

private theorem mul7 (x y : V) : red7 (cm x y) = red7 x * red7 y := by
  have h : (7 : ZMod 7) = 0 := by decide
  ext i j; fin_cases i <;> fin_cases j <;> simp [red7, cm]
  · linear_combination
      ((x 1 : ZMod 7) * (y 2 : ZMod 7) + (x 1 : ZMod 7) * (y 3 : ZMod 7) -
                    (x 2 : ZMod 7) * (y 1 : ZMod 7) -
                  (x 2 : ZMod 7) * (y 2 : ZMod 7) -
                3 * (x 2 : ZMod 7) * (y 3 : ZMod 7) -
              (x 3 : ZMod 7) * (y 1 : ZMod 7) -
            2 * (x 3 : ZMod 7) * (y 2 : ZMod 7) -
          5 * (x 3 : ZMod 7) * (y 3 : ZMod 7)) *
        h
  · linear_combination
      ((x 1 : ZMod 7) * (y 2 : ZMod 7) + (x 1 : ZMod 7) * (y 3 : ZMod 7) -
              (x 2 : ZMod 7) * (y 1 : ZMod 7) -
            3 * (x 2 : ZMod 7) * (y 3 : ZMod 7) -
          5 * (x 3 : ZMod 7) * (y 3 : ZMod 7)) *
        h
  · linear_combination
      ((x 1 : ZMod 7) * (y 2 : ZMod 7) - (x 2 : ZMod 7) * (y 1 : ZMod 7) -
                (x 2 : ZMod 7) * (y 3 : ZMod 7) -
              (x 3 : ZMod 7) * (y 1 : ZMod 7) -
            2 * (x 3 : ZMod 7) * (y 2 : ZMod 7) -
          6 * (x 3 : ZMod 7) * (y 3 : ZMod 7)) *
        h
  · linear_combination
      ((x 1 : ZMod 7) * (y 2 : ZMod 7) - (x 2 : ZMod 7) * (y 1 : ZMod 7) -
                (x 2 : ZMod 7) * (y 2 : ZMod 7) -
              2 * (x 2 : ZMod 7) * (y 3 : ZMod 7) -
            (x 3 : ZMod 7) * (y 2 : ZMod 7) -
          7 * (x 3 : ZMod 7) * (y 3 : ZMod 7)) *
        h

private theorem det7 (x : V) : (red7 x).det = (N x : ZMod 7) := by
  have h : (7 : ZMod 7) = 0 := by decide
  simp [red7, N, det_fin_two];
  linear_combination
    ((x 0 : ZMod 7) * (x 3 : ZMod 7) - (x 2 : ZMod 7) ^ 2 -
          4 * (x 2 : ZMod 7) * (x 3 : ZMod 7) -
        2 * (x 3 : ZMod 7) ^ 2) *
      h

private def lifts : Fin 6 → V :=
  ![![0, 1, 0, 0], ![-1, 1, 0, 1], ![-1, 1, -1, 1], ![0, -1, 0, 0], ![0, -1, 0, -1],
    ![0, -1, 1, -1]]

private def red (x : V) : M 5 × M 7 :=
  (red5 x, red7 x)

private def gen (i : Fin 6) :=
  red (lifts i)

private def G :=
  Submonoid.closure (Set.range gen)

private theorem mapMul (x y : V) : red (cm x y) = red x * red y :=
  Prod.ext (mul5 x y) (mul7 x y)

private theorem liftsNorm : ∀ i : Fin 6, N (lifts i) = 1 := by decide +kernel

private theorem image {m : M 5 × M 7} (hm : m ∈ G) : ∃ x : V, N x = 1 ∧ red x = m := by
  induction hm using Submonoid.closure_induction with
  | mem x h => obtain ⟨i, rfl⟩ := h; exact ⟨lifts i, liftsNorm i, rfl⟩
  | one => exact ⟨![1, 0, 0, 0], by decide +kernel, by decide +kernel⟩
  | mul x y _ _ hx hy =>
    obtain ⟨v, hv, rfl⟩ := hx; obtain ⟨w, hw, rfl⟩ := hy
    exact ⟨cm v w, by rw [normMul, hv, hw, mul_one], mapMul _ _⟩

private def up {K : Type*} [Field K] (t : K) : Matrix (Fin 2) (Fin 2) K :=
  !![1, t; 0, 1]

private def lo {K : Type*} [Field K] (t : K) : Matrix (Fin 2) (Fin 2) K :=
  !![1, 0; t, 1]

private theorem elem {K : Type*} [Field K] (H : Submonoid (Matrix (Fin 2) (Fin 2) K))
    (hu : ∀ t : K, up t ∈ H) (hl : ∀ t : K, lo t ∈ H) (m : Matrix (Fin 2) (Fin 2) K)
    (h : m.det = 1) : m ∈ H := by
  have mid (a b c d : K) (hc : c ≠ 0) (eq : a * d - b * c = 1) : !![a, b; c, d] ∈ H := by
    have e : up ((a - 1) / c) * lo c * up ((d - 1) / c) = !![a, b; c, d] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [up, lo] <;> field_simp <;>
        first
        | linear_combination eq
        | linear_combination -eq
        | ring
    rw [← e]; exact H.mul_mem (H.mul_mem (hu _) (hl _)) (hu _)
  rw [eta_fin_two m] at h ⊢; rw [det_fin_two] at h; dsimp at h
  by_cases c : m 1 0 = 0
  · rw [c] at h ⊢; simp only [mul_zero, sub_zero] at h
    have a : m 0 0 ≠ 0 := by intro e; rw [e, zero_mul] at h; exact zero_ne_one h
    have hx := mid (m 0 0) (m 0 1) (m 0 0) (m 1 1 + m 0 1) a (by linear_combination h)
    have e :
      lo (-1 : K) * !![m 0 0, m 0 1; m 0 0, m 1 1 + m 0 1] = !![m 0 0, m 0 1; 0, m 1 1] := by
      simp [lo]
    rw [← e]; exact H.mul_mem (hl _) hx
  · exact mid _ _ _ _ c h

private theorem upP {K : Type*} [Field K] (n : ℕ) : up (1 : K) ^ n = up (n : K) := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [up]
  | succ n ih => rw [pow_succ, ih]; simp [up, add_comm]

private theorem loP {K : Type*} [Field K] (n : ℕ) : lo (1 : K) ^ n = lo (n : K) := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [lo]
  | succ n ih => rw [pow_succ, ih]; simp [lo]

private def words : Fin 4 → List (Fin 6) :=
  ![[0, 1, 2, 4, 2, 4, 5, 1], [3, 4, 2, 1, 5, 1, 5, 4], [2, 0, 1, 2, 0, 2, 0, 2, 4],
    [1, 5, 1, 0, 1, 0, 1, 2, 0]]

private def ends : Fin 4 → (M 5 × M 7) :=
  ![(up 1, 1), (lo 1, 1), (1, up 1), (1, lo 1)]

private theorem wordEq : ∀ i : Fin 4, ((words i).map gen).prod = ends i := by decide +kernel

private theorem atEnds (i : Fin 4) : ends i ∈ G := by
  rw [← wordEq]; apply G.list_prod_mem
  intro g h; obtain ⟨j, _, rfl⟩ := List.mem_map.mp h; exact Submonoid.subset_closure ⟨j, rfl⟩

private theorem allPairs (x : M 5) (y : M 7) (hx : x.det = 1) (hy : y.det = 1) : (x, y) ∈ G := by
  let F : Submonoid (M 5) :=
    { carrier := {a | (a, 1) ∈ G}, one_mem' := G.one_mem,
      mul_mem' := by intro a b ha hb; simpa using G.mul_mem ha hb }
  let H : Submonoid (M 7) :=
    { carrier := {a | (1, a) ∈ G}, one_mem' := G.one_mem,
      mul_mem' := by intro a b ha hb; simpa using G.mul_mem ha hb }
  have A : up (1 : ZMod 5) ∈ F := atEnds 0; have B : lo (1 : ZMod 5) ∈ F := atEnds 1
  have C : up (1 : ZMod 7) ∈ H := atEnds 2; have D : lo (1 : ZMod 7) ∈ H := atEnds 3
  have f (t : ZMod 5) : up t ∈ F := by
    simpa only [upP, ZMod.natCast_zmod_val] using F.pow_mem A t.val
  have g (t : ZMod 5) : lo t ∈ F := by
    simpa only [loP, ZMod.natCast_zmod_val] using F.pow_mem B t.val
  have j (t : ZMod 7) : up t ∈ H := by
    simpa only [upP, ZMod.natCast_zmod_val] using H.pow_mem C t.val
  have k (t : ZMod 7) : lo t ∈ H := by
    simpa only [loP, ZMod.natCast_zmod_val] using H.pow_mem D t.val
  have e : (x, 1) ∈ G := elem F f g x hx; have d : (1, y) ∈ G := elem H j k y hy;
  simpa using G.mul_mem e d

private def dets (p : ℕ) [NeZero p] :=
  Finset.univ.filter (fun x : M p ↦ x.det = 1)

private abbrev positive (x : M 5) :=
  (if x 0 0 ≠ 0 then (x 0 0).val else (x 1 0).val) ∈ ({ 1, 2 } : Finset ℕ)

private def oriented :=
  (dets 5).filter positive

private theorem cards : (dets 5).card = 120 ∧ (dets 7).card = 336 ∧ oriented.card = 60 := by
  unfold oriented dets positive; simp_rw [Matrix.det_fin_two]; decide +kernel

private theorem signSelect (x : M 5) (h : x.det = 1) : positive (-x) ↔ ¬positive x :=
  (by simp_rw [Matrix.det_fin_two]; unfold positive; decide +kernel :
      ∀ x : M 5, x.det = 1 → (positive (-x) ↔ ¬positive x))
    x h

private theorem normQ (x : V) :
    ((N x : ℤ) : ℚ) =
      (emb x).re ^ 2 + (emb x).imI ^ 2 - 3 * (emb x).imJ ^ 2 - 3 * (emb x).imK ^ 2 :=
  by simp [N, emb]; ring

private theorem both (x : M 5) (y : M 7) :
    (∃ z : V, N z = 1 ∧ red z = (x, y)) ↔ x.det = 1 ∧ y.det = 1 := by
  constructor
  · rintro ⟨z, h, e⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; rw [det5, det7, h]; norm_num
  · rintro ⟨h, k⟩; exact image (allPairs _ _ h k)

/-- **Simultaneous reduction of discriminant-six units at five and seven**

Let $i^2=-1,j^2=3,ij=-ji,k=(1+i+j+ij)/2$ and $O=\mathbb Z+\mathbb Zi+\mathbb Zj+\mathbb Zk$.
At $p=5,7$, send $i$ to $\begin{pmatrix}0&-1\\1&0\end{pmatrix}$ and $j$ to
$\begin{pmatrix}r&s\\s&-r\end{pmatrix}$ with $(r,s)=(2,2),(1,3)$ respectively.
The units $A=i$, $B=-1+i+k$, $C=-1+i-j+k$ have norm one. Write lowercase letters for
their inverses, $U=\begin{pmatrix}1&1\\0&1\end{pmatrix}$ and
$L=\begin{pmatrix}1&0\\1&1\end{pmatrix}$. Reading products from left to right, the words
$ABCbCbcB,abCBcBcb,CABCACACb,BcBABABCA$ give $(U,1),(L,1),(1,U),(1,L)$.
Thus the simultaneous image of the norm-one elements is all of
$\mathrm{SL}_2(\mathbb F_5)\times\mathrm{SL}_2(\mathbb F_7)$, of size $120\cdot336=40320$.
For the diagonal central sign choose the representative whose first nonzero entry in
$(x_{11},x_{21})$ at five is 1 or 2. This leaves 20160 representatives.

Source: John Voight, [Quaternion Algebras](https://jvoight.github.io/quat-book.pdf#page=714),
(37.8.13), p. 694, and Figure 37.9.7 with (37.9.9), p. 698. -/
public theorem simultaneous_reduction_of_the_discriminant_six_units_at_five_and_seven :
    let e (x : Fin 4 → ℤ) : QuaternionAlgebra ℚ (-1) 0 3 :=
      ⟨x 0 + (x 3 : ℚ) / 2, x 1 + (x 3 : ℚ) / 2, x 2 + (x 3 : ℚ) / 2, (x 3 : ℚ) / 2⟩
    let n (x : Fin 4 → ℤ) : ℤ :=
      (x 0) ^ 2 + (x 0) * (x 3) + (x 1) ^ 2 + (x 1) * (x 3) - 3 * (x 2) ^ 2 -
          3 * (x 2) * (x 3) -
        (x 3) ^ 2
    let r5 (x : Fin 4 → ℤ) : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
      !![(x 0 : ZMod 5) + 2 * (x 2 : ZMod 5) + 3 * (x 3 : ZMod 5),
          -(x 1 : ZMod 5) + 2 * (x 2 : ZMod 5) + 4 * (x 3 : ZMod 5);
        (x 1 : ZMod 5) + 2 * (x 2 : ZMod 5),
          (x 0 : ZMod 5) - 2 * (x 2 : ZMod 5) + 3 * (x 3 : ZMod 5)]
    let r7 (x : Fin 4 → ℤ) : Matrix (Fin 2) (Fin 2) (ZMod 7) :=
      !![(x 0 : ZMod 7) + (x 2 : ZMod 7) + 3 * (x 3 : ZMod 7),
          -(x 1 : ZMod 7) + 3 * (x 2 : ZMod 7) + 5 * (x 3 : ZMod 7);
        (x 1 : ZMod 7) + 3 * (x 2 : ZMod 7) + 6 * (x 3 : ZMod 7),
          (x 0 : ZMod 7) - (x 2 : ZMod 7) + 5 * (x 3 : ZMod 7)]
    let r (x : Fin 4 → ℤ) := (r5 x, r7 x)
    let g : Fin 6 → Fin 4 → ℤ :=
      ![![0, 1, 0, 0], ![-1, 1, 0, 1], ![-1, 1, -1, 1], ![0, -1, 0, 0], ![0, -1, 0, -1],
        ![0, -1, 1, -1]]
    let w : Fin 4 → List (Fin 6) :=
      ![[0, 1, 2, 4, 2, 4, 5, 1], [3, 4, 2, 1, 5, 1, 5, 4], [2, 0, 1, 2, 0, 2, 0, 2, 4],
        [1, 5, 1, 0, 1, 0, 1, 2, 0]]
    let values :
      Fin 4 → (Matrix (Fin 2) (Fin 2) (ZMod 5) × Matrix (Fin 2) (Fin 2) (ZMod 7)) :=
      ![(!![1, 1; 0, 1], 1), (!![1, 0; 1, 1], 1), (1, !![1, 1; 0, 1]), (1, !![1, 0; 1, 1])]
    let d5 := Finset.univ.filter (fun x : Matrix (Fin 2) (Fin 2) (ZMod 5) ↦ x.det = 1)
    let d7 := Finset.univ.filter (fun x : Matrix (Fin 2) (Fin 2) (ZMod 7) ↦ x.det = 1)
    let pos (x : Matrix (Fin 2) (Fin 2) (ZMod 5)) :=
      (if x 0 0 ≠ 0 then (x 0 0).val else (x 1 0).val) ∈ ({ 1, 2 } : Finset ℕ)
    (∀ x, (n x : ℚ) = (e x).re ^ 2 + (e x).imI ^ 2 - 3 * (e x).imJ ^ 2 - 3 * (e x).imK ^ 2) ∧
      (∀ x y, ∃ z, e z = e x * e y ∧ r z = r x * r y ∧ n z = n x * n y) ∧
        (∀ j : Fin 6, n (g j) = 1) ∧
          (∀ j : Fin 3,
              e (g ⟨j.val, by omega⟩) * e (g ⟨j.val + 3, by omega⟩) = 1 ∧
                e (g ⟨j.val + 3, by omega⟩) * e (g ⟨j.val, by omega⟩) = 1) ∧
            (∀ j : Fin 4, ((w j).map (fun i ↦ r (g i))).prod = values j) ∧
              (∀ x y, (∃ z, n z = 1 ∧ r z = (x, y)) ↔ x.det = 1 ∧ y.det = 1) ∧
                d5.card = 120 ∧
                  d7.card = 336 ∧
                    (d5 ×ˢ d7).card = 40320 ∧
                      (∀ x, x.det = 1 → (pos (-x) ↔ ¬pos x)) ∧
                        ((d5.filter pos) ×ˢ d7).card = 20160 := by
  intro e n r5 r7 r g w vals d5 d7 pos; obtain ⟨c5, c7, ct⟩ := cards
  refine
    ⟨normQ, fun x y ↦ ⟨cm x y, embMul _ _, mapMul _ _, normMul _ _⟩, liftsNorm, ?_, wordEq,
      both, c5, c7, ?_, signSelect, ?_⟩
  · intro j; fin_cases j <;> constructor <;> apply QuaternionAlgebra.ext <;> decide +kernel
  · change ((dets 5) ×ˢ (dets 7)).card = _; rw [Finset.card_product, c5, c7]
  · change (oriented ×ˢ (dets 7)).card = _; rw [Finset.card_product, ct, c7]

end MetaMathlibExt
