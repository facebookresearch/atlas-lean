/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# A word in three integral Heisenberg matrices

Write the upper entries in positions $(1,2),(2,3),(1,3)$ as $x,y,z$. The coordinate $y$ counts
letters $b$. As long as a suffix has at most one $b$, its $z$ is nonpositive. We track equality:
prepending $ac$ costs one unit of $z$ before a $b$ is present, while prepending $a^{-1}$ costs
one when a $b$ is already present.
-/

namespace Matrix

private abbrev Mat := Matrix (Fin 3) (Fin 3) ℤ

private def upper (x y z : ℤ) : Mat := !![1, x, z; 0, 1, y; 0, 0, 1]

private lemma upper_mul (x y z u v w : ℤ) :
    upper x y z * upper u v w = upper (x + u) (y + v) (z + w + x * v) := by
  simp [upper, add_comm, add_left_comm, add_assoc]

local notation "A" => upper 1 0 (-1)
local notation "B" => upper 0 1 0
local notation "D" => upper (-1) 0 0

private theorem word_coordinates (w : List Mat) (hw : ∀ t ∈ w, t = A ∨ t = B ∨ t = D) :
    ∃ x y z : ℤ, w.prod = upper x y z ∧ 0 ≤ y ∧ (y ≤ 1 → z ≤ 0) ∧
      (y = 0 → z = 0 → ∃ n : ℕ, w = List.replicate n D ∧ x = -(n : ℤ)) ∧
      (y = 1 → z = 0 → ∃ m n : ℕ,
        w = List.replicate m A ++ [B] ++ List.replicate n D ∧ x = (m : ℤ) - n) := by
  induction w with
  | nil =>
    refine ⟨0, 0, 0, by simp [upper, one_fin_three], le_rfl, fun _ => le_rfl,
      fun _ _ => ⟨0, rfl, by simp⟩, ?_⟩
    omega
  | cons t w ih =>
    obtain ⟨x, y, z, he, hy, hz, hz₀, hz₁⟩ := ih fun u hu => hw u (List.mem_cons_of_mem _ hu)
    rw [List.prod_cons, he]
    rcases hw t List.mem_cons_self with rfl | rfl | rfl
    · rw [upper_mul]
      refine ⟨_, _, _, rfl, by omega, ?_, ?_, ?_⟩
      · clear hz₀ hz₁; omega
      · intro h k; exfalso; clear hz₀ hz₁; omega
      intro h k
      obtain ⟨m, n, rfl, hx⟩ := hz₁ (by omega) (by omega)
      exact ⟨m + 1, n, by simp [List.replicate_succ], by omega⟩
    · rw [upper_mul]
      refine ⟨_, _, _, rfl, by omega, ?_, ?_, ?_⟩
      · clear hz₀ hz₁; omega
      · intro h k; exfalso; clear hz₀ hz₁; omega
      intro h k
      obtain ⟨n, rfl, hx⟩ := hz₀ (by omega) (by omega)
      exact ⟨0, n, rfl, by omega⟩
    · rw [upper_mul]
      refine ⟨_, _, _, rfl, by omega, ?_, ?_, ?_⟩
      · clear hz₀ hz₁; omega
      · intro h k
        obtain ⟨n, rfl, hx⟩ := hz₀ (by omega) (by omega)
        exact ⟨n + 1, by rw [List.replicate_succ], by omega⟩
      · intro h k; exfalso; clear hz₀ hz₁; omega

/-- **A single Heisenberg coordinate forces the order of letters.**
In the integral upper unitriangular group of size three, put $a=I+E_{12}$, $b=I+E_{23}$ and
$c=I-E_{13}$. A finite word in $ac,b,a^{-1}$ has product $b$ if and only if, for some $m\ge 0$,
it consists of $m$ copies of $ac$, one $b$, then $m$ copies of $a^{-1}$ in that order.

See also V. Roman'kov, Undecidability of the submonoid membership problem for a sufficiently
large finite direct power of the Heisenberg group, Siberian Electronic Mathematical Reports 20
(2023), no. 1, 293–305; arXiv:2209.14786v1 (not read; unverified).
This formalization makes no claim of independence or priority. -/
public theorem heisenberg_prod_eq_b_iff :
    let ac : Matrix (Fin 3) (Fin 3) ℤ := !![1,1,-1; 0,1,0; 0,0,1]
    let b : Matrix (Fin 3) (Fin 3) ℤ := !![1,0,0; 0,1,1; 0,0,1]
    let ai : Matrix (Fin 3) (Fin 3) ℤ := !![1,-1,0; 0,1,0; 0,0,1]
    ∀ w : List (Matrix (Fin 3) (Fin 3) ℤ), (∀ x ∈ w, x = ac ∨ x = b ∨ x = ai) →
      (w.prod = b ↔ ∃ m : ℕ, w = List.replicate m ac ++ [b] ++ List.replicate m ai) := by
  intro ac b ai w hw
  constructor
  · intro h
    obtain ⟨x, y, z, he, -, -, -, hblock⟩ := word_coordinates w hw
    have eq := he.symm.trans h
    have hx : x = 0 := congrArg (fun M : Mat => M 0 1) eq
    have hy : y = 1 := congrArg (fun M : Mat => M 1 2) eq
    have hz : z = 0 := congrArg (fun M : Mat => M 0 2) eq
    obtain ⟨m, n, hm, hmn⟩ := hblock hy hz
    exact ⟨m, by rw [show m = n by omega] at hm ⊢; exact hm⟩
  · rintro ⟨m, rfl⟩
    clear hw
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.replicate_succ, List.replicate_succ', List.cons_append, List.cons_append,
        ← List.append_assoc, List.prod_cons, List.prod_append, ih, List.prod_singleton]
      change A * (B * D) = B
      rw [upper_mul, upper_mul]
      rfl

end Matrix
