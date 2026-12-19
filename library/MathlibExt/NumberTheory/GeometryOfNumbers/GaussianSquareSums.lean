/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Classify sums of two and three Gaussian squares

## References

* P. L. Clark, [*Geometry of Numbers with Applications to Number Theory*](https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/geometryofnumbers.pdf), 2015, §17.4, Lemma 17.9 and Theorem 17.10, pp. 130–131.
-/

namespace GaussianInt

private lemma coords (x y z w : ℤ) :
    (⟨x,y⟩ : GaussianInt)^2 + (⟨z,w⟩ : GaussianInt)^2 =
      ⟨x^2-y^2+z^2-w^2, 2*(x*y+z*w)⟩ := by
  ext <;> simp [pow_two] <;> ring

private lemma obstruction {x y z w : ℤ} (h : (x ^ 2 - y ^ 2 + z ^ 2 - w ^ 2) % 4 = 2) :
    (x*y+z*w)%2 = 0 := by
  have H : ((x : ZMod 4)^2-y^2+z^2-w^2) = 2 := by
    have h' : x^2-y^2+z^2-w^2 ≡ 2 [ZMOD 4] := h
    exact_mod_cast (ZMod.intCast_eq_intCast_iff ..).mpr h'
  have tab := (by decide +kernel : ∀ a b c d : ZMod 4, a^2-b^2+c^2-d^2 = 2 →
    a*b+c*d = 0 ∨ a*b+c*d = 2) (x : ZMod 4) y z w H
  have hc (k : ℤ) (hk : (x : ZMod 4)*y+z*w = k) : x*y+z*w ≡ k [ZMOD 4] :=
    (ZMod.intCast_eq_intCast_iff ..).mp (by push_cast; exact hk)
  rcases tab with h₀ | h₂
  · have e := hc 0 (by simpa using h₀); unfold Int.ModEq at e; omega
  · have e := hc 2 (by simpa using h₂); unfold Int.ModEq at e; omega

/-- **Niven's Gaussian two-square theorem.** The Gaussian integer $a+2bi$ is the sum of two
Gaussian squares precisely when $a$ is not $2\pmod4$ or $b$ is even.

Source: P. L. Clark, [*Geometry of Numbers with Applications to Number Theory*](https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/geometryofnumbers.pdf), 2015, §17.4, Lemma 17.9 and Theorem 17.10, pp. 130–131. -/
public theorem exists_two_gaussian_squares (a b : ℤ) :
    (∃ u v : GaussianInt, u^2 + v^2 = ⟨a,2*b⟩) ↔ a%4 ≠ 2 ∨ b%2 = 0 := by
  constructor
  · rintro ⟨⟨x,y⟩, ⟨z,w⟩, h⟩
    rw [coords] at h; obtain ⟨hr,hi⟩ := Zsqrtd.mk.inj h
    have he : x*y+z*w=b := by linarith
    exact or_iff_not_imp_left.mpr (fun ha ↦ he ▸ obstruction (hr ▸ not_not.mp ha))
  · intro H
    let k := a/4; let l := b/2
    have ha : a = 4*k + a%4 := by dsimp [k]; omega
    have hb : b = 2*l + b%2 := by dsimp [l]; omega
    rcases (by omega : a%4 = 0 ∨ a%4 = 1 ∨ a%4 = 2 ∨ a%4 = 3) with A|A|A|A <;>
      rcases (by omega : b%2 = 0 ∨ b%2 = 1) with B|B
    · refine ⟨⟨k + 1, l⟩, ⟨-l, k - 1⟩, ?_⟩
      rw [coords]; apply Zsqrtd.ext <;> dsimp <;> nlinarith [ha,hb]
    · refine ⟨⟨k + l + 1, -k + l + 1⟩, ⟨k - l, k + l⟩, ?_⟩
      rw [coords]; apply Zsqrtd.ext <;> dsimp <;> nlinarith [ha,hb]
    · refine ⟨⟨2 * k + 1, 2 * l⟩, ⟨-2 * l, 2 * k⟩, ?_⟩
      rw [coords]; apply Zsqrtd.ext <;> dsimp <;> nlinarith [ha,hb]
    · refine ⟨⟨2 * k + 1, 2 * l + 1⟩, ⟨-2 * l - 1, 2 * k⟩, ?_⟩
      rw [coords]; apply Zsqrtd.ext <;> dsimp <;> nlinarith [ha,hb]
    · refine ⟨⟨k + l + 1, -k + l⟩, ⟨k - l + 1, k + l⟩, ?_⟩
      rw [coords]; apply Zsqrtd.ext <;> dsimp <;> nlinarith [ha,hb]
    · omega
    · refine ⟨⟨2 * k + 2, 2 * l⟩, ⟨-2 * l, 2 * k + 1⟩, ?_⟩
      rw [coords]; apply Zsqrtd.ext <;> dsimp <;> nlinarith [ha,hb]
    · refine ⟨⟨2 * k + 2, 2 * l + 1⟩, ⟨-2 * l - 1, 2 * k + 1⟩, ?_⟩
      rw [coords]; apply Zsqrtd.ext <;> dsimp <;> nlinarith [ha,hb]

/-- **Niven–Joly's Gaussian three-square theorem.** A Gaussian integer is the sum of three
Gaussian squares if and only if its imaginary part is even.

Source: P. L. Clark, [*Geometry of Numbers with Applications to Number Theory*](https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/geometryofnumbers.pdf), 2015, §17.4, Lemma 17.9 and Theorem 17.10, pp. 130–131. -/
public theorem exists_three_gaussian_squares (g : GaussianInt) :
    (∃ u v w : GaussianInt, u^2 + v^2 + w^2 = g) ↔ Even g.im := by
  constructor
  · rintro ⟨⟨x,y⟩,⟨z,w⟩,⟨s,t⟩,rfl⟩
    exact ⟨x*y+z*w+s*t, by simp [pow_two]; ring⟩
  · rcases g with ⟨a,c⟩; rintro ⟨b,hb⟩; change c = b+b at hb
    have hc : c = 2*b := by omega
    by_cases h : b%2 = 0
    · obtain ⟨u,v,hu⟩ := (exists_two_gaussian_squares a b).mpr (Or.inr h)
      exact ⟨u,v,0,by simp [hu,hc]⟩
    · obtain ⟨u,v,hu⟩ := (exists_two_gaussian_squares a (b-1)).mpr (Or.inr (by omega))
      refine ⟨u,v,⟨1,1⟩, ?_⟩
      rw [hu]; ext <;> simp [pow_two]; linarith

end GaussianInt
