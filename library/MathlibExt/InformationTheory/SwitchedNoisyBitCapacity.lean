/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Convex.Combination

namespace InformationTheory

open Real Set

-- Intended reading, not formalized here: a gate activates a binary symmetric channel with
-- crossover `d` and otherwise outputs an independent fair bit. For a controlled gate, `w` is the
-- activation probability and `r` the probability of sending `1` when active; for a hidden gate
-- active with probability `s`, the output is a binary symmetric channel with crossover `z`.
-- The identification of these expressions with mutual informations is not proved here.
/-- **Maxima of two binary-entropy information expressions, and their comparison.**
Let $s,d\in[0,1]$ and let $h$ be binary entropy in nats. For $w,r\in\mathbb R$ put
$f(w,r)=h\bigl((1-w)/2+w((1-r)d+r(1-d))\bigr)-\bigl((1-w)\log 2+w\,h(d)\bigr)$. The greatest value
of $f(w,r)$ over $w\in[0,s]$ and $r\in[0,1]$ is $s(\log 2-h(d))$. With $z=(1-s)/2+sd$, the
greatest value of $h((1-r)z+r(1-z))-h(z)$ over $r\in[0,1]$ is $\log 2-h(z)$. Moreover
$\log 2-h(z)\le s(\log 2-h(d))$, with equality exactly when $s=0$, $s=1$ or $d=1/2$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part IV, Exercise IV.20(a–c), p. 465, asks to compare a fixed activation
schedule, joint modulation and a hidden independent switch. The single-letter maxima in nats
and the exact strictness conditions are proved here, not a block coding theorem.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem switched_noisy_bit_capacity (s d : ℝ) (hs : s ∈ Icc 0 1) (hd : d ∈ Icc 0 1) :
    let onInfo := fun (w r : ℝ) => binEntropy ((1-w)/2+w*((1-r)*d+r*(1-d))) -
      ((1-w)*log 2+w*binEntropy d)
    let z := (1-s)/2+s*d
    let hidden := fun r => binEntropy ((1-r)*z+r*(1-z))-binEntropy z
    IsGreatest {v | ∃ w ∈ Icc 0 s, ∃ r ∈ Icc 0 1, onInfo w r = v} (s*(log 2-binEntropy d)) ∧
      IsGreatest (hidden '' Icc 0 1) (log 2-binEntropy z) ∧
      log 2-binEntropy z ≤ s*(log 2-binEntropy d) ∧
      (log 2-binEntropy z = s*(log 2-binEntropy d) ↔ s=0 ∨ s=1 ∨ d=1/2) := by
  intro onInfo z hidden
  have half : (1/2:ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  have ent : binEntropy (1/2) = log 2 := by simp [one_div]
  have active : IsGreatest {v | ∃ w ∈ Icc 0 s, ∃ r ∈ Icc 0 1, onInfo w r=v}
      (s*(log 2-binEntropy d)) := by
    constructor
    · refine ⟨s,⟨hs.1,le_rfl⟩,1/2,half,?_⟩
      dsimp [onInfo];rw [show (1-s)/2+s*((1-1/2)*d+1/2*(1-d))=1/2 by ring,ent];ring
    · rintro v ⟨w,hw,r,_,rfl⟩;dsimp only [onInfo]
      nlinarith [@binEntropy_le_log_two ((1-w)/2+w*((1-r)*d+r*(1-d))),
        mul_nonneg (sub_nonneg.mpr hw.2) (sub_nonneg.mpr (@binEntropy_le_log_two d))]
  have independent : IsGreatest (hidden '' Icc 0 1) (log 2-binEntropy z) := by
    constructor
    · refine ⟨1/2,half,?_⟩;dsimp only [hidden];rw [show (1-1/2)*z+1/2*(1-z)=1/2 by ring,ent]
    · rintro _ ⟨r,_,rfl⟩;exact sub_le_sub_right binEntropy_le_log_two _
  have hz : (1-s) • (1/2:ℝ)+s • d=z := by change (1-s)*(1/2)+s*d=(1-s)/2+s*d;ring
  have bound := strictConcave_binEntropy.concaveOn.2 half hd
    (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel _ _)
  rw [hz] at bound;simp only [smul_eq_mul,ent] at bound
  refine ⟨active,independent,by linarith,?_⟩
  constructor
  · intro e;by_contra h;push Not at h
    have g := strictConcave_binEntropy.2 half hd h.2.2.symm
      (sub_pos.mpr (lt_of_le_of_ne hs.2 h.2.1)) (lt_of_le_of_ne hs.1 h.1.symm) (sub_add_cancel _ _)
    rw [hz] at g;simp only [smul_eq_mul,ent] at g;linarith
  · rintro (rfl|rfl|rfl)
    · simp [z]
    · simp [z]
    · have e : z=1/2 := by dsimp [z];ring
      rw [e,ent];ring

end InformationTheory
