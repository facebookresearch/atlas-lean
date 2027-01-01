/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.SoftwiredParsimony.Integer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Real substitution costs from integer Sankoff minima

For nonnegative substitution costs, rounding down at scale `m` loses less than one per arc.
For a finite alphabet on a displayed tree, this bounds the error independently of the
assignment. The supremum over positive scales recovers the exact real minimum.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Phylogenetics.Parsimony

open Finset Relation Binary

variable {V X A : Type} [Fintype V] [DecidableEq V] [DecidableEq A]
  (G : Digraph V) [DecidableRel G.Adj] (r : V) (hd : G.IsAcyclic)
  (hr : ∀ v, ReflTransGen G.Adj r v) (leaf : X ≃ ↥G.leaves) (W : A → A → ℝ)

/-- Take the natural floor of the scaled cost, sending negative values to zero. -/
noncomputable def scaled (m : ℕ) (a b : A) : ℕ := ⌊(m : ℝ) * W a b⌋₊

/-- Compile a site on the displayed tree of one switching, with costs at scale `m`.
Reachability specifies the network model. Compilation uses the supplied switching directly. -/
noncomputable def compile (G : Digraph V) [DecidableRel G.Adj] (r : V) (hd : G.IsAcyclic)
    (_hr : ∀ v, ReflTransGen G.Adj r v) (leaf : X ≃ ↥G.leaves) (W : A → A → ℝ)
    (obs : X → A) (s : Switch G r) (m : ℕ) : Code A :=
  encodeTree G r hd leaf (scaled W m) obs s

variable [Fintype A]

/-- Real `sSup` of the rescaled integer Sankoff optima at positive scales, replacing infinity
by zero. For compiled sites `optimum_spec` rules out infinity. For an arbitrary family
of codes an unbounded range gives the default real `sSup` value zero. -/
noncomputable def site (tree : ℕ → Code A) : ℝ :=
  sSup (Set.range fun n : ℕ =>
    (((univ.inf (sankoff id (tree (n + 1)))).untopD 0 : ℕ) : ℝ) / ((n : ℝ) + 1))

private theorem rounding {I : Type} (E : Finset I) (w : I → ℝ) (hw : ∀ i ∈ E, 0 ≤ w i)
    (m : ℕ) :
    ((∑ i ∈ E, ⌊(m : ℝ) * w i⌋₊ : ℕ) : ℝ) ≤ m * ∑ i ∈ E, w i ∧
    m * ∑ i ∈ E, w i ≤ ((∑ i ∈ E, ⌊(m : ℝ) * w i⌋₊ : ℕ) : ℝ) + E.card := by
  rw [Nat.cast_sum, mul_sum]
  refine ⟨sum_le_sum (fun i hi => Nat.floor_le (mul_nonneg (by positivity) (hw i hi))), ?_⟩
  have h : ∑ i ∈ E, (m : ℝ) * w i ≤ ∑ i ∈ E, ((⌊(m : ℝ) * w i⌋₊ : ℝ) + 1) :=
    sum_le_sum (fun i _ => (Nat.lt_floor_add_one _).le)
  simpa [sum_add_distrib] using h

private theorem rescale {c : ℝ} (d : ℕ → ℝ) (b : ℕ)
    (bounds : ∀ m : ℕ, d m ≤ m * c ∧ m * c ≤ d m + b) :
    sSup (Set.range fun n : ℕ => d (n + 1) / ((n : ℝ) + 1)) = c := by
  let S := Set.range fun n : ℕ => d (n + 1) / ((n : ℝ) + 1)
  have upper : ∀ y ∈ S, y ≤ c := by
    rintro _ ⟨n, rfl⟩
    rw [div_le_iff₀ (by positivity), mul_comm]
    simpa using (bounds (n + 1)).1
  change sSup S = c
  refine le_antisymm (csSup_le (Set.range_nonempty _) upper) ?_
  by_contra! hs
  obtain ⟨n, hn⟩ := exists_nat_gt ((b : ℝ) / (c - sSup S))
  rw [div_lt_iff₀ (by linarith)] at hn
  have hb : BddAbove S := ⟨c, fun _ => upper _⟩
  have hl := le_csSup hb (show d (n + 1) / ((n : ℝ) + 1) ∈ S from ⟨n, rfl⟩)
  rw [div_le_iff₀ (by positivity)] at hl
  have he := (bounds (n + 1)).2
  push_cast at he
  nlinarith

/-- For nonnegative real costs, a finite alphabet and a reachable finite DAG labelled on
its original leaves, the compiled site value is the exact displayed-tree minimum. -/
theorem site_eq (hw : ∀ a b, 0 ≤ W a b) (obs : X → A) (s : Switch G r) :
    site (compile G r hd hr leaf W obs s) = treeCost leaf W obs (displayed r G hd s) := by
  let T := displayed r G hd s
  let d := fun m => (((optimum (compile G r hd hr leaf W obs s m)).untopD 0 : ℕ) : ℝ)
  apply rescale d T.2.card
  intro m
  have h₁ (f : V → A) :
      ((charge (scaled W m) T f : ℕ) : ℝ) ≤ m * charge W T f ∧
      m * charge W T f ≤ ((charge (scaled W m) T f : ℕ) : ℝ) + T.2.card :=
    rounding T.2 (fun e => W (f e.1) (f e.2)) (fun _ _ => hw _ _) m
  obtain ⟨f, hf, he, hmin⟩ := optimum_spec G r hd leaf (scaled W m) obs s
  have heq : d m = ((charge (scaled W m) T f : ℕ) : ℝ) := by
    unfold d compile
    rw [he]
    exact congrArg Nat.cast (WithTop.untopD_coe 0 (charge (scaled W m) T f))
  have hleast := treeCost_least leaf r hd W obs T
  obtain ⟨g, hg, cost⟩ := hleast.1
  rw [heq]
  constructor
  · exact (Nat.cast_le.mpr (hmin g hg)).trans ((h₁ g).1.trans_eq (congrArg _ cost))
  · have hle : treeCost leaf W obs T ≤ charge W T f := hleast.2 ⟨f, hf, rfl⟩
    exact (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg m)).trans (h₁ f).2

end Cslib.Bioinformatics.Phylogenetics.Parsimony
