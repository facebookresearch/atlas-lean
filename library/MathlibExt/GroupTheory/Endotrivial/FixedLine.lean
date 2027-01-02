/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Endotrivial.FixedBlocks

/-!
# A character line in the projected space

Let `S` be a nontrivial p-subgroup acting by restriction on a finite `G`-set `X`
of size prime to a prime `p`. Work over a field of characteristic `p`. Suppose
invariant weights compose on blocks fixed by nontrivial subgroups of `S` and give
a normalizer character along the translates of an `S`-fixed point. Take an invariant
idempotent agreeing with the weights divided by `|X|` on these blocks. Project
the weight column and normalized row through the chosen point, both initially
supported on the `S`-fixed points. Their projections pair to one, and their outer
product recovers the idempotent on the specified blocks.
-/

@[expose] public section

namespace Endotrivial

local notation:max "N " D:max => Subgroup.normalizer (SetLike.coe (D : Subgroup _))

variable {G X k : Type*} [Group G] [MulAction G X] [Field k] {S : Subgroup G}

private theorem fixed_iff (n : N S) (x : X) :
    (n : G) • x ∈ MulAction.fixedPoints S X ↔ x ∈ MulAction.fixedPoints S X := by
  have act (a : N S) (y : X) (hy : y ∈ MulAction.fixedPoints S X) :
      (a : G) • y ∈ MulAction.fixedPoints S X := by
    intro s
    have h : (a : G)⁻¹ * s * a ∈ S := by
      simpa using (Subgroup.mem_normalizer_iff.mp (a⁻¹ : N S).2 s).mp s.2
    change (s : G) • (a : G) • y = _
    have e : ((a : G)⁻¹ * s * a) • y = y := hy ⟨_, h⟩
    have h := congrArg ((a : G) • ·) e
    rw [← mul_smul, ← mul_assoc, mul_inv_cancel_left, mul_smul] at h
    exact h
  exact ⟨fun h => by simpa using act n⁻¹ _ h, act n x⟩

variable [Fintype X] {p : ℕ} [Fact p.Prime] [CharP k p]

private theorem sum_supported (hs : IsPGroup p S) (f : X → k) (c : k)
    (he : ∀ x ∈ MulAction.fixedPoints S X, f x = c)
    (hz : ∀ x ∉ MulAction.fixedPoints S X, f x = 0) :
    ∑ x, f x = (Fintype.card X : k) * c := by
  refine sum_fixed_value hs f c ?_ he
  intro g x
  by_cases hx : x ∈ MulAction.fixedPoints S X
  · rw [hx g]
  · have hn := (fixed_iff (S := S) ⟨g, Subgroup.le_normalizer g.2⟩ x).not.mpr hx
    exact (hz _ hn).trans (hz x hx).symm

/-- Let a nontrivial p-subgroup `S` for a prime `p` act by restriction on a finite
`G`-set of nonzero size in a field of characteristic `p`. Suppose an invariant
weight matrix composes on every nontrivial fixed block, and the row through
an `S`-fixed point gives the specified character on its normalizer translates.
If an invariant idempotent agrees on these blocks with the weights divided
by the size of the set, it fixes a column and row transforming by inverse
characters, with pairing one and outer product equal to the idempotent on
each such block. -/
theorem fixed_line (hs : IsPGroup p S) (hn : S ≠ ⊥) (hx : (Fintype.card X : k) ≠ 0)
    (χ : N S →* kˣ) (o : X) (ho : o ∈ MulAction.fixedPoints S X)
    (W B : Matrix X X k) (hw : Invariant G W) (hm : Composes S W)
    (he : ∀ n : N S, W o ((n : G) • o) = ↑(χ n))
    (hi : Invariant G B) (hb : B * B = B)
    (hf : ∀ D ≤ S, D ≠ ⊥ → ∀ i j : X, i ∈ MulAction.fixedPoints D X →
      j ∈ MulAction.fixedPoints D X → B i j = (Fintype.card X : k)⁻¹ * W i j) :
    ∃ u v : X → k, B.mulVec u = u ∧ Matrix.vecMul v B = v ∧ v ⬝ᵥ u = 1 ∧
      (∀ n : N S, ∀ i, u ((n : G) • i) = ↑(χ n⁻¹) * u i) ∧
      (∀ n : N S, ∀ i, v ((n : G) • i) = ↑(χ n) * v i) ∧
      ∀ D ≤ S, D ≠ ⊥ → ∀ i j : X, i ∈ MulAction.fixedPoints D X →
        j ∈ MulAction.fixedPoints D X → B i j = u i * v j := by
  classical
  let c := (Fintype.card X : k)⁻¹
  let O := MulAction.fixedPoints S X
  let a (i : X) := if i ∈ O then W i o else 0
  let b (i : X) := if i ∈ O then c * W o i else 0
  let u := B.mulVec a
  let v := Matrix.vecMul b B
  have down {D : Subgroup G} (hd : D ≤ S) {l : X} (hl : l ∈ O) :
      l ∈ MulAction.fixedPoints D X := fun d => hl ⟨d, hd d.2⟩
  have col (D : Subgroup G) (hd : D ≤ S) (h : D ≠ ⊥) (i : X)
      (fi : i ∈ MulAction.fixedPoints D X) : u i = W i o := by
    refine (sum_supported hs (fun l => B i l * a l) (c * W i o) ?_ ?_).trans
      (mul_inv_cancel_left₀ hx _)
    · intro l fl
      rw [hf D hd h i l fi (down hd fl), show a l = W l o from ite_eq_left fl,
        mul_assoc, hm D hd h i l o fi (down hd fl) (down hd ho)]
    · intro l fl
      simp only [a, O, ite_eq_right fl, mul_zero]
  have row (D : Subgroup G) (hd : D ≤ S) (h : D ≠ ⊥) (j : X)
      (fj : j ∈ MulAction.fixedPoints D X) : v j = c * W o j := by
    refine (sum_supported hs (fun l => b l * B l j) (c * (c * W o j)) ?_ ?_).trans
      (mul_inv_cancel_left₀ hx _)
    · intro l fl
      rw [hf D hd h l j (down hd fl) fj, show b l = c * W o l from ite_eq_left fl,
        mul_mul_mul_comm, hm D hd h o l j (down hd ho) (down hd fl) fj, mul_assoc]
    · intro l fl
      simp only [b, O, ite_eq_right fl, zero_mul]
  have hu : B.mulVec u = u := by rw [show u = B.mulVec a from rfl, Matrix.mulVec_mulVec, hb]
  refine ⟨u, v, hu, by rw [show v = Matrix.vecMul b B from rfl, Matrix.vecMul_vecMul, hb],
    ?_, ?_, ?_, ?_⟩
  · change Matrix.vecMul b B ⬝ᵥ u = _
    rw [← Matrix.dotProduct_mulVec, hu]
    refine (sum_supported hs (fun i => b i * u i) c ?_ ?_).trans (mul_inv_cancel₀ hx)
    · intro i fi
      rw [show b i = c * W o i from ite_eq_left fi, col S le_rfl hn i fi, mul_assoc,
        hm S le_rfl hn o i o ho fi ho, show W o o = 1 by simpa using he 1, mul_one]
    · intro i fi
      simp only [b, O, ite_eq_right fi, zero_mul]
  · intro n i
    have ha (l : X) : a ((n : G) • l) = ↑(χ n⁻¹) * a l := by
      simp only [a, O, fixed_iff n]
      split
      · next fl =>
          rw [← he, mul_comm, hm S le_rfl hn l o _ fl ho ((fixed_iff n⁻¹ o).mpr ho)]
          simpa using hw (n : G) l ((n⁻¹ : N S).val • o)
      · rw [mul_zero]
    change (∑ l, B ((n : G) • i) l * a l) = _ * ∑ l, B i l * a l
    rw [← Equiv.sum_comp (MulAction.toPerm (n : G)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by
      simp only [MulAction.toPerm_apply, hi (n : G), ha, mul_left_comm]
  · intro n j
    have hv (l : X) : b ((n : G) • l) = ↑(χ n) * b l := by
      simp only [b, O, fixed_iff n]
      split
      · next fl =>
          rw [← he, mul_left_comm, ← hw (n : G) o l,
            hm S le_rfl hn o _ _ ho ((fixed_iff n o).mpr ho) ((fixed_iff n l).mpr fl)]
      · rw [mul_zero]
    change (∑ l, b l * B l ((n : G) • j)) = _ * ∑ l, b l * B l j
    rw [← Equiv.sum_comp (MulAction.toPerm (n : G)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by
      simp only [MulAction.toPerm_apply, hi (n : G), hv, mul_assoc]
  · intro D hd h i j fi fj
    rw [hf D hd h i j fi fj, col D hd h i fi, row D hd h j fj, mul_left_comm,
      hm D hd h i o j fi (down hd ho) fj]

end Endotrivial
