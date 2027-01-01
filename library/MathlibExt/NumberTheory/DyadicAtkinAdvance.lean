/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Matrix.Mul

/-!
# Coefficient checks for finite dyadic Atkin operators

The slope and Smith defect computations use different truncations and weights. Each checks
its own tables; the passage from the tabulated coefficients to the series is common to both.
-/

@[expose] public section

namespace DyadicAtkinAdvance.Internal
open Finset Matrix

abbrev Series :=
  ℕ → ℤ

def conv (a b : Series) (n : ℕ) : ℤ :=
  ∑ j ∈ range (n + 1), a j * b (n - j)

def unit (n : ℕ) : ℤ :=
  if n = 0 then 1 else 0

def eisen (n : ℕ) : ℤ :=
  if n = 0 then 1 else 24 * ∑ j ∈ range (n + 1), if j % 2 = 1 ∧ j ∣ n then (j : ℤ) else 0

def doubled (n : ℕ) : ℤ :=
  if n % 2 = 0 then eisen (n / 2) else 0

def readAt (a : Array ℤ) (n : ℕ) : ℤ :=
  a.getD n 0

variable {Case : Type} (height : Case → ℕ) (weight : Case → ℤ)
  (basisC : Case → ℕ → Series) (dd ee : Series) (ep : ℕ → Series)

abbrev J (i : Case) :=
  Fin (height i)

def columns (i : Case) : Matrix (J height i) (J height i) ℤ := fun r c =>
  basisC i (c.val + 1) (r.val + 1)

def extracted (i : Case) : Matrix (J height i) (J height i) ℤ := fun r c =>
  basisC i (c.val + 1) (2 * (r.val + 1))

def baseOK (i : Case) (n : ℕ) : Prop :=
  if weight i < 0 then conv ee (basisC i 0) n = unit n
  else basisC i 0 n = ep (weight i).toNat n

instance instBase (i : Case) (n : ℕ) : Decidable (baseOK weight basisC ee ep i n) := by
  unfold baseOK
  infer_instance

def advance (i : Case) (r : J height i) : Prop :=
  ∀ n : Fin (2 * height i + 1),
    basisC i (r.val + 1) n.val = conv dd (basisC i r.val) n.val

instance instAdvance (i : Case) (r : J height i) :
    Decidable (advance height basisC dd i r) := by
  unfold advance; infer_instance

variable {height weight basisC dd ee ep} {B : ℕ} {ee2 : Series}

lemma conv_eq {a b f : Series} (h : ∀ j : Fin B, a j.val = b j.val) {r : ℕ} (hr : r < B) :
    conv a f r = conv b f r := by
  unfold conv
  apply sum_congr rfl
  intro j hj
  rw [h ⟨j, lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hj)) hr⟩]

variable (inputs : ∀ j : Fin B, eisen j.val = ee j.val ∧ doubled j.val = ee2 j.val)
include inputs

lemma coordEq (coord : ∀ j : Fin B, conv ee2 (fun n => unit n + 24 * dd n) j.val = ee j.val)
    (r : ℕ) (hr : r < B) : conv doubled (fun n => unit n + 24 * dd n) r = eisen r := by
  rw [conv_eq (fun j => (inputs j).2) hr, coord ⟨r, hr⟩, (inputs ⟨r, hr⟩).1]

lemma wtEq {w : ℕ}
    (wtNext : ∀ v : Fin w, ∀ j : Fin B, ep (v.val + 1) j.val = conv ee (ep v.val) j.val)
    (v r : ℕ) (hv : v < w) (hr : r < B) : ep (v + 1) r = conv eisen (ep v) r := by
  rw [conv_eq (fun j => (inputs j).1) hr, wtNext ⟨v, hv⟩ ⟨r, hr⟩]

lemma seed
    (bases : ∀ i : Case, ∀ n : Fin (2 * height i + 1), baseOK weight basisC ee ep i n.val)
    (i : Case) (le : 2 * height i < B) (n : ℕ) (hn : n ≤ 2 * height i) :
    if weight i < 0 then conv eisen (basisC i 0) n = unit n
    else basisC i 0 n = ep (weight i).toNat n := by
  rw [conv_eq (fun j => (inputs j).1) (lt_of_le_of_lt hn le)]
  exact bases i ⟨n, Nat.lt_succ_of_le hn⟩

end DyadicAtkinAdvance.Internal
