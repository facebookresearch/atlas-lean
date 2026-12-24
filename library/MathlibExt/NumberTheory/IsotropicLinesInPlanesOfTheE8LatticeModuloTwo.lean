/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.FinEnum
public import Mathlib.Data.BitVec
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Isotropic lines in planes of the E8 lattice modulo two -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def q (x : BitVec 8) : ℕ :=
  ((x.getLsbD 0).toNat + (x.getLsbD 1).toNat + (x.getLsbD 2).toNat + (x.getLsbD 3).toNat +
                          (x.getLsbD 4).toNat +
                        (x.getLsbD 5).toNat +
                      (x.getLsbD 6).toNat +
                    (x.getLsbD 7).toNat +
                  (x.getLsbD 0 && x.getLsbD 1).toNat +
                (x.getLsbD 1 && x.getLsbD 2).toNat +
              (x.getLsbD 2 && x.getLsbD 3).toNat +
            (x.getLsbD 2 && x.getLsbD 4).toNat +
          (x.getLsbD 4 && x.getLsbD 5).toNat +
        (x.getLsbD 5 && x.getLsbD 6).toNat +
      (x.getLsbD 6 && x.getLsbD 7).toNat) %
    2

private def zeros (x y : BitVec 8) : ℕ :=
  (1 - q x) + (1 - q y) + (1 - q (x ^^^ y))

private def through (x : BitVec 8) (v : Fin 4) : ℕ :=
  ((univ : Finset (BitVec 8)).filter (fun y ↦ y ≠ 0 ∧ y < (x ^^^ y) ∧ zeros x y = v.val)).card

private def byFirst (x : BitVec 8) (v : Fin 4) : ℕ :=
  ((univ : Finset (BitVec 8)).filter
      (fun y ↦ x ≠ 0 ∧ x < y ∧ y < (x ^^^ y) ∧ zeros x y = v.val)).card

private def tone (x : BitVec 8) :=
  (100783041795528315980245824265570767408310102111643801535569079481364884083166 : ℕ).testBit
      x.toNat |>.toNat

private theorem qT (x : BitVec 8) : q x = tone x :=
  (by decide +kernel : ∀ x : BitVec 8, q x = tone x) x

private def small (x y : BitVec 8) :=
  (1 - tone x) + (1 - tone y) + (1 - tone (x ^^^ y))

private theorem smallEq (x y : BitVec 8) : zeros x y = small x y := by simp [zeros, small, qT]

private def weight0 : Array ℕ :=
  #[14751055034633728, 14183706709196825, 12481661904093206, 12481661950593792, 618475290642,
    618513336576, 10212268830621714, 10212268868667648, 412316860428, 412342224384,
    412342224384, 412316860444, 412316860428, 412342224384, 6808179220414476,
    6808179245778432, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def weight1 : Array ℕ :=
  #[35176451765428096, 34041755148373180, 31772258989345592, 31772259061210130,
    10213918136109360, 10213918199519250, 27233335394994480, 27233335458404370,
    6809278757406240, 6809278799679500, 6809278799679500, 6809278757406208, 6809278757406240,
    6809278799679500, 18155556929996320, 18155556972269580, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0]

private def weight2 : Array ℕ :=
  #[20426736760590848, 19859251103997475, 19291765388221474, 19291765341720896,
    27233747775264798, 27233747737218864, 17022097419933726, 17022097381887792,
    18155831850176532, 18155831824812576, 18155831824812576, 18155831850176548,
    18155831850176532, 18155831824812576, 11348064946622484, 11348064921258528, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def weight3 : Array ℕ :=
  #[1202590842880, 1202664821120, 1168302969088, 1168231104542, 17020448114446080,
    17020448051036190, 1030855560960, 1030792151070, 11346965409630720, 11346965367357460,
    11346965367357460, 11346965409630720, 11346965409630720, 11346965367357460, 687237040640,
    687194767380, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def weight (x : BitVec 8) (v : Fin 4) : ℕ :=
  (((![weight0, weight1, weight2, weight3] v)[x.toNat / 8]!).shiftRight (7 * (x.toNat % 8))) %
    128

private def target (x : BitVec 8) (v : Fin 4) : ℕ :=
  if tone x = 0 then (![0, 28, 64, 35] : Fin 4 → ℕ) v else (![28, 63, 36, 0] : Fin 4 → ℕ) v

private def auditX (x : BitVec 8) : Prop :=
  ∀ v : Fin 4,
    ((univ : Finset (BitVec 8)).filter
            (fun y ↦ x ≠ 0 ∧ x < y ∧ y < (x ^^^ y) ∧ small x y = v.val)).card =
        weight x v ∧
      (x ≠ 0 →
        ((univ : Finset (BitVec 8)).filter
              (fun y ↦ y ≠ 0 ∧ y < (x ^^^ y) ∧ small x y = v.val)).card =
          target x v)

private theorem block0 : ∀ t : Fin 8, auditX (BitVec.ofNat 8 (0 + t.val)) := by
  unfold auditX
  decide +kernel

private theorem block1 : ∀ t : Fin 8, auditX (BitVec.ofNat 8 (8 + t.val)) := by
  unfold auditX
  decide +kernel

private theorem block2 : ∀ t : Fin 8, auditX (BitVec.ofNat 8 (16 + t.val)) := by
  unfold auditX; decide +kernel

private theorem block3 : ∀ t : Fin 8, auditX (BitVec.ofNat 8 (24 + t.val)) := by
  unfold auditX; decide +kernel

private theorem block4 : ∀ t : Fin 8, auditX (BitVec.ofNat 8 (32 + t.val)) := by
  unfold auditX; decide +kernel

private theorem block5 : ∀ t : Fin 8, auditX (BitVec.ofNat 8 (40 + t.val)) := by
  unfold auditX; decide +kernel

private theorem block6 : ∀ t : Fin 8, auditX (BitVec.ofNat 8 (48 + t.val)) := by
  unfold auditX; decide +kernel

private theorem block7 : ∀ t : Fin 8, auditX (BitVec.ofNat 8 (56 + t.val)) := by
  unfold auditX; decide +kernel

private theorem block8 : ∀ t : Fin 8, auditX (BitVec.ofNat 8 (64 + t.val)) := by
  unfold auditX; decide +kernel

private theorem block9 : ∀ t : Fin 8, auditX (BitVec.ofNat 8 (72 + t.val)) := by
  unfold auditX; decide +kernel

private theorem block10 : ∀ t : Fin 8, auditX (BitVec.ofNat 8 (80 + t.val)) := by
  unfold auditX; decide +kernel

private theorem block11 : ∀ t : Fin 8, auditX (BitVec.ofNat 8 (88 + t.val)) := by
  unfold auditX; decide +kernel

private theorem block12 : ∀ t : Fin 8, auditX (BitVec.ofNat 8 (96 + t.val)) := by
  unfold auditX; decide +kernel

private theorem block13 : ∀ t : Fin 8, auditX (BitVec.ofNat 8 (104 + t.val)) := by
  unfold auditX; decide +kernel

private theorem block14 : ∀ t : Fin 8, auditX (BitVec.ofNat 8 (112 + t.val)) := by
  unfold auditX; decide +kernel

private theorem block15 : ∀ t : Fin 8, auditX (BitVec.ofNat 8 (120 + t.val)) := by
  unfold auditX; decide +kernel

private theorem block16 : ∀ t : Fin 8, auditX (BitVec.ofNat 8 (128 + t.val)) := by
  unfold auditX; decide +kernel

private theorem block17 : ∀ t : Fin 8, auditX (BitVec.ofNat 8 (136 + t.val)) := by
  unfold auditX; decide +kernel

private theorem block18 : ∀ t : Fin 8, auditX (BitVec.ofNat 8 (144 + t.val)) := by
  unfold auditX; decide +kernel

private theorem block19 : ∀ t : Fin 8, auditX (BitVec.ofNat 8 (152 + t.val)) := by
  unfold auditX; decide +kernel

private theorem block20 : ∀ t : Fin 8, auditX (BitVec.ofNat 8 (160 + t.val)) := by
  unfold auditX; decide +kernel

private theorem block21 : ∀ t : Fin 8, auditX (BitVec.ofNat 8 (168 + t.val)) := by
  unfold auditX; decide +kernel

private theorem block22 : ∀ t : Fin 8, auditX (BitVec.ofNat 8 (176 + t.val)) := by
  unfold auditX; decide +kernel

private theorem block23 : ∀ t : Fin 8, auditX (BitVec.ofNat 8 (184 + t.val)) := by
  unfold auditX; decide +kernel

private theorem block24 : ∀ t : Fin 8, auditX (BitVec.ofNat 8 (192 + t.val)) := by
  unfold auditX; decide +kernel

private theorem block25 : ∀ t : Fin 8, auditX (BitVec.ofNat 8 (200 + t.val)) := by
  unfold auditX; decide +kernel

private theorem block26 : ∀ t : Fin 8, auditX (BitVec.ofNat 8 (208 + t.val)) := by
  unfold auditX; decide +kernel

private theorem block27 : ∀ t : Fin 8, auditX (BitVec.ofNat 8 (216 + t.val)) := by
  unfold auditX; decide +kernel

private theorem block28 : ∀ t : Fin 8, auditX (BitVec.ofNat 8 (224 + t.val)) := by
  unfold auditX; decide +kernel

private theorem block29 : ∀ t : Fin 8, auditX (BitVec.ofNat 8 (232 + t.val)) := by
  unfold auditX; decide +kernel

private theorem block30 : ∀ t : Fin 8, auditX (BitVec.ofNat 8 (240 + t.val)) := by
  unfold auditX; decide +kernel

private theorem block31 : ∀ t : Fin 8, auditX (BitVec.ofNat 8 (248 + t.val)) := by
  unfold auditX; decide +kernel

private theorem allX (x : BitVec 8) : auditX x := by
  let b : Fin 32 := ⟨x.toNat / 8, by have l : x.toNat < 256 := x.isLt; omega⟩;
  let t : Fin 8 := Fin.ofNat 8 x.toNat;
  have h : ∀ b : Fin 32, auditX (BitVec.ofNat 8 (8 * b.val + t.val)) := by
    intro b; fin_cases b
    · exact block0 t
    · exact block1 t
    · exact block2 t
    · exact block3 t
    · exact block4 t
    · exact block5 t
    · exact block6 t
    · exact block7 t
    · exact block8 t
    · exact block9 t
    · exact block10 t
    · exact block11 t
    · exact block12 t
    · exact block13 t
    · exact block14 t
    · exact block15 t
    · exact block16 t
    · exact block17 t
    · exact block18 t
    · exact block19 t
    · exact block20 t
    · exact block21 t
    · exact block22 t
    · exact block23 t
    · exact block24 t
    · exact block25 t
    · exact block26 t
    · exact block27 t
    · exact block28 t
    · exact block29 t
    · exact block30 t
    · exact block31 t
  have e : 8 * b.val + t.val = x.toNat := by
    change 8 * (x.toNat / 8) + x.toNat % 8 = x.toNat
    omega
  have v := h b; rw [e] at v; simpa using v

set_option maxHeartbeats 2000000 in
-- Use the incidence certificates for all 256 residue classes in the finite census.
/-- **Isotropic lines in planes of the E8 lattice modulo two**

Reduce half the squared norm of the $E_8$ lattice modulo two in its simple-root basis.
There are 135 nonzero isotropic points and 120 anisotropic points. According as a plane has
zero, one, two, or three isotropic nonzero points, the numbers of planes are 1120, 3780,
4320, and 1575. The numbers through each isotropic point are 0, 28, 64, and 35; through
each anisotropic point they are 28, 63, 36, and 0.

The eight coordinates are coefficients in the basis numbered by Cohn. Addition is exclusive
or. The three nonzero points of any plane are $x,y,x+y$. Ordering them by their integer
representatives counts each plane exactly once; when $x$ is fixed one orders just the other
two points. Isotropy means that the reduction of half the squared norm vanishes.

Source: Henry Cohn,
[A conceptual breakthrough in sphere packing](https://arxiv.org/pdf/1611.01685v1#page=8),
arXiv:1611.01685v1 (2016), §3, formula (3.1) and the squared-norm expression on p. 8. The
incidence counts are derived here from the integral Gram form. -/
public theorem isotropic_lines_in_planes_of_the_e8_lattice_modulo_two :
    let q (x : BitVec 8) : ℕ :=
      ((x.getLsbD 0).toNat + (x.getLsbD 1).toNat + (x.getLsbD 2).toNat + (x.getLsbD 3).toNat +
                              (x.getLsbD 4).toNat +
                            (x.getLsbD 5).toNat +
                          (x.getLsbD 6).toNat +
                        (x.getLsbD 7).toNat +
                      (x.getLsbD 0 && x.getLsbD 1).toNat +
                    (x.getLsbD 1 && x.getLsbD 2).toNat +
                  (x.getLsbD 2 && x.getLsbD 3).toNat +
                (x.getLsbD 2 && x.getLsbD 4).toNat +
              (x.getLsbD 4 && x.getLsbD 5).toNat +
            (x.getLsbD 5 && x.getLsbD 6).toNat +
          (x.getLsbD 6 && x.getLsbD 7).toNat) %
        2
    let zeros (x y : BitVec 8) : ℕ := (1 - q x) + (1 - q y) + (1 - q (x ^^^ y))
    let through (x : BitVec 8) (v : Fin 4) : ℕ :=
      ((univ : Finset (BitVec 8)).filter
          (fun y ↦ y ≠ 0 ∧ y < (x ^^^ y) ∧ zeros x y = v.val)).card
    let byFirst (x : BitVec 8) (v : Fin 4) : ℕ :=
      ((univ : Finset (BitVec 8)).filter
          (fun y ↦ x ≠ 0 ∧ x < y ∧ y < (x ^^^ y) ∧ zeros x y = v.val)).card
    ((univ : Finset (BitVec 8)).filter (fun x ↦ x ≠ 0 ∧ q x = 0)).card = 135 ∧
      ((univ : Finset (BitVec 8)).filter (fun x ↦ q x = 1)).card = 120 ∧
        (∀ v : Fin 4,
            ∑ x : BitVec 8, byFirst x v = (![1120, 3780, 4320, 1575] : Fin 4 → ℕ) v) ∧
          ∀ x : BitVec 8,
            x ≠ 0 →
              ∀ v : Fin 4,
                through x v =
                  (if q x = 0 then (![0, 28, 64, 35] : Fin 4 → ℕ) v
                  else (![28, 63, 36, 0] : Fin 4 → ℕ) v) := by
  intro q zeros through byFirst
  refine
    ⟨(by decide +kernel :
        ((univ : Finset (BitVec 8)).filter (fun x ↦ x ≠ 0 ∧ MetaMathlibExt.q x = 0)).card =
          135),
      (by decide +kernel :
        ((univ : Finset (BitVec 8)).filter (fun x ↦ MetaMathlibExt.q x = 1)).card = 120),
      ?_, ?_⟩
  · intro v;
    have ex (x : BitVec 8) : byFirst x v = weight x v := by
      unfold byFirst
      change
        ((univ : Finset (BitVec 8)).filter
              (fun y ↦
                x ≠ 0 ∧ x < y ∧ y < (x ^^^ y) ∧ MetaMathlibExt.zeros x y = v.val)).card =
          _;
      simp_rw [smallEq]; exact ((allX x) v).1
    simp_rw [ex];
    exact
      (by decide +kernel :
          ∀ v : Fin 4, ∑ x : BitVec 8, weight x v = (![1120, 3780, 4320, 1575] : Fin 4 → ℕ) v)
        v
  · intro x hx v;
    change MetaMathlibExt.through x v = (if MetaMathlibExt.q x = 0 then _ else _);
    unfold MetaMathlibExt.through; rw [qT]; simp_rw [smallEq]; exact ((allX x) v).2 hx

end MetaMathlibExt
