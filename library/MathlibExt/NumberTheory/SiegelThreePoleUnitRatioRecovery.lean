/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.DedekindDomain.SInteger
public import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # Siegel's three-pole unit ratios -/

namespace MetaMathlibExt
open IsDedekindDomain NumberField

private def sUnit {K : Type*} [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))
    (x : K) : Prop := ∃ u : (S.integer K)ˣ, (u.val : K) = x

private lemma unitRatio {K : Type*} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
    {a b c d : K} (ha : sUnit S a) (hb : sUnit S b) (hc : sUnit S c) (hd : sUnit S d) :
    sUnit S ((a/b)*(c/d)) := by
  obtain ⟨a,rfl⟩ := ha; obtain ⟨b,rfl⟩ := hb; obtain ⟨c,rfl⟩ := hc; obtain ⟨d,rfl⟩ := hd
  let F := Units.map (S.integer K).val.toMonoidHom
  refine ⟨(a/b)*(c/d),?_⟩
  change ((F ((a/b)*(c/d))).val : K) = _
  simp only [map_mul,map_div,Units.val_mul,Units.val_div_eq_div_val]; rfl

/-- **Three unit pole factors give a unit equation and recover the projective point.**
Let $S$ be a finite set of finite primes in a number field. Suppose the differences of the
three distinct poles $a,b,c$, and the linear factors $X-aY,X-bY,X-cY$, are $S$-units.
With $g=(X-aY)/(X-cY)$, the ratios $u=\frac{b-c}{b-a}\,g$ and
$v=\frac{c-a}{b-a}\cdot\frac{X-bY}{X-cY}$ are $S$-units with $u+v=1$, and $g$ recovers
$[X:Y]=[a-gc:1-g]$; in particular equal ratios determine equal projective points.

Source: P. L. Clark, [*Supplementary Lecture Notes on Elliptic Curves*](https://web.archive.org/web/20210107203142id_/http://math.uga.edu/~pete/8430Elliptic_Curves.pdf),
§15.2, proof of Theorem 15.2, pp. 84–85, gives the unit-ratio construction and recovery.
The identity $u+v=1$ in this normalization is derived here. -/
public theorem siegel_three_pole_unit_ratio_recovery (K : Type*) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (a b c X Y : K) :
    let U (z : K) := ∃ u : ((S : Set (HeightOneSpectrum (𝓞 K))).integer K)ˣ, (u.val : K) = z
    let g := (X - a*Y)/(X - c*Y)
    let u := (b-c)/(b-a) * g
    let v := (c-a)/(b-a) * ((X-b*Y)/(X-c*Y))
    U (b-c) → U (b-a) → U (c-a) → U (X-a*Y) → U (X-b*Y) → U (X-c*Y) →
    U u ∧ U v ∧ u + v = 1 ∧
      (∃ t : K, t ≠ 0 ∧ a-g*c = t*X ∧ 1-g = t*Y) ∧
      ∀ X' Y' : K, X'-c*Y' ≠ 0 → (X'-a*Y')/(X'-c*Y') = g → X*Y' = X'*Y := by
  dsimp only; intro hbc hba hca h1 h2 h3
  have nz {z : K} (h : sUnit (S : Set (HeightOneSpectrum (𝓞 K))) z) : z ≠ 0 := by
    obtain ⟨w,rfl⟩ := h
    exact (w.isUnit.map ((S : Set (HeightOneSpectrum (𝓞 K))).integer K).val.toMonoidHom).ne_zero
  have B := nz hba; have D := nz h3; have C := nz hca
  have D' : X-Y*c ≠ 0 := by simpa only [mul_comm Y c] using D
  refine ⟨unitRatio hbc hba h1 h3,unitRatio hca hba h2 h3,?_,?_,?_⟩
  · field_simp; ring
  · refine ⟨(a-c)/(X-c*Y),div_ne_zero (sub_ne_zero.mpr (sub_ne_zero.mp C).symm) D,?_,?_⟩ <;>
      field_simp [D,D'] <;> ring
  · intro X' Y' H E; have cross := (div_eq_div_iff H D).mp E
    apply mul_left_cancel₀ C
    linear_combination cross

end MetaMathlibExt
