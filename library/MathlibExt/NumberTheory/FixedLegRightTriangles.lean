/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Finset.Insert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Right triangles with a prescribed leg

## References

* T. Weston, [*Algebraic Number Theory*](https://sites.google.com/view/taweston/home),
  Exercise 2.1, p. 50, and Solution 2.1, p. 140.
-/

namespace MetaMathlibExt

/-- **Integral right triangles with a fixed leg.**
For a positive integer $n$, pairs $(x,z)$ of positive integers satisfying $n^2+x^2=z^2$
correspond bijectively to positive integer pairs $u<v$ with $uv=n^2$ and $u,v$ of the same
parity. The maps are $(x,z)\mapsto(z-x,z+x)$ and $(u,v)\mapsto((v-u)/2,(v+u)/2)$.

Source: T. Weston, [*Algebraic Number Theory*](https://sites.google.com/view/taweston/home),
Exercise 2.1, p. 50, and Solution 2.1, p. 140. The general bijection is derived here from
the fixed-leg computation. -/
public def fixedLegTriangleEquiv (n : ℤ) (hn : 0 < n) :
    {a : ℤ × ℤ // 0 < a.1 ∧ 0 < a.2 ∧ n^2+a.1^2=a.2^2} ≃
      {b : ℤ × ℤ // 0 < b.1 ∧ b.1 < b.2 ∧ b.1*b.2=n^2 ∧ b.1%2=b.2%2} where
  toFun a := by
    obtain ⟨⟨x,z⟩,hx,hz,he⟩ := a; dsimp only at hx hz he
    have hlt : x<z := by
      by_contra! h; nlinarith [mul_self_le_mul_self hz.le h, mul_self_pos.mpr hn.ne']
    exact ⟨(z-x,z+x),by dsimp; omega,by dsimp; omega,by dsimp; nlinarith,by dsimp; omega⟩
  invFun b := by
    obtain ⟨⟨u,v⟩,hu,hv,he,hp⟩ := b; dsimp only at *
    let x := (v-u)/2; let z := (v+u)/2
    have h₁ : 2*x=v-u := by dsimp [x]; omega
    have h₂ : 2*z=v+u := by dsimp [z]; omega
    refine ⟨(x,z),by dsimp; omega,by dsimp; omega,?_⟩
    change n^2+x^2=z^2
    have h₃ := congrArg (fun t : ℤ ↦ t^2) h₁
    have h₄ := congrArg (fun t : ℤ ↦ t^2) h₂
    nlinarith
  left_inv := by rintro ⟨⟨x,z⟩,h⟩; apply Subtype.ext; apply Prod.ext <;> dsimp <;> omega
  right_inv := by
    rintro ⟨⟨u,v⟩,hu,hv,he,hp⟩; dsimp only at hp; apply Subtype.ext
    apply Prod.ext <;> dsimp <;> omega

/-- **The four positive integral right triangles with leg twenty-one.**
For positive integers $x$ and $z$, one has $21^2+x^2=z^2$ exactly for the four pairs
$(20,29),(28,35),(72,75),(220,221)$, where $z$ is the hypotenuse.

Source: T. Weston, [*Algebraic Number Theory*](https://sites.google.com/view/taweston/home),
Exercise 2.1, p. 50, and Solution 2.1, p. 140. -/
public theorem leg_twenty_one_right_triangles {x z : ℤ} (hx : 0 < x) (hz : 0 < z) :
    21^2+x^2=z^2 ↔ (x,z) ∈ ({(20,29),(28,35),(72,75),(220,221)} : Finset (ℤ × ℤ)) := by
  simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
  constructor
  · intro h
    let a := fixedLegTriangleEquiv 21 (by decide) ⟨(x,z),hx,hz,h⟩
    have hu : 0<z-x := a.property.1
    have hv : z-x<z+x := a.property.2.1
    have he : (z-x)*(z+x)=441 := a.property.2.2.1
    have hl : z-x<21 := by
      by_contra! hn; nlinarith [mul_le_mul_of_nonneg_right hn (by omega : 0≤z+x),
        mul_le_mul_of_nonneg_left (show 22 ≤ z+x by omega) (by decide : (0:ℤ) ≤ 21)]
    have hd : z-x ∣ 441 := ⟨_,he.symm⟩
    have T : ∀ k : Fin 21, 0 < k.val → (k.val : ℤ) ∣ 441 →
        k.val=1 ∨ k.val=3 ∨ k.val=7 ∨ k.val=9 := by decide
    have hh := T ⟨(z-x).toNat,by omega⟩ (by dsimp; omega)
      (by dsimp; simpa [Int.toNat_of_nonneg hu.le] using hd)
    rcases hh with h|h|h|h <;> dsimp at h <;> have H : z-x = _ := Int.toNat_of_nonneg hu.le |>.symm
      <;> rw [h] at H <;> rw [H] at he <;> omega
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide

end MetaMathlibExt
