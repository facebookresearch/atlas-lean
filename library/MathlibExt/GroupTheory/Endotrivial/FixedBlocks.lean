/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Endotrivial.OrbitSums
public import MathlibExt.GroupTheory.Endotrivial.FiniteMatrices

/-!
# Projection on fixed points

Let a group act on a finite set `X` of size prime to a prime `p`. Over a field
of characteristic `p`, take invariant weights that compose on triples fixed by
each nontrivial subgroup of a given p-subgroup. The invariant matrices agreeing
with these weights divided by `|X|` on those blocks are closed under multiplication.
When the weights come from one character of a finite group, this family contains
an idempotent.
-/

@[expose] public section

namespace Endotrivial

variable {G X H k : Type*} [Group G] [MulAction G X] [Group H] [Field k]

/-- A kernel on a group action is invariant if its entries are constant on
the diagonal orbits of ordered pairs. -/
def Invariant (G : Type*) [Group G] [MulAction G X] (A : Matrix X X k) : Prop :=
  ∀ g : G, ∀ i j : X, A (g • i) (g • j) = A i j

/-- On the points fixed by each nontrivial subgroup of `S`, the weight
for a pair is the product of the weights through any intermediate fixed point. -/
def Composes (S : Subgroup G) (W : Matrix X X k) : Prop :=
  ∀ D ≤ S, D ≠ ⊥ → ∀ i l j : X, i ∈ MulAction.fixedPoints D X →
    l ∈ MulAction.fixedPoints D X → j ∈ MulAction.fixedPoints D X →
      W i l * W l j = W i j

/-- Let `S` be a p-subgroup for a prime `p`, acting by restriction on a finite
`G`-set `X` of nonzero size in a field of characteristic `p`. Suppose an invariant
kernel takes values in the image of a character of a finite group and composes
on fixed points for every nontrivial subgroup of `S`. There is an invariant
idempotent with the prescribed weights divided by `|X|` on all these blocks. -/
theorem fixed_projector {p : ℕ} [Fact p.Prime] [CharP k p] [Finite H] [Fintype X]
    {S : Subgroup G} (hs : IsPGroup p S) (hx : (Fintype.card X : k) ≠ 0)
    (χ : H →* kˣ) (W : Matrix X X k) (hi : Invariant G W) (hm : Composes S W)
    (hr : ∀ i j, ∃ h, W i j = ↑(χ h)) :
    ∃ B : Matrix X X k, Invariant G B ∧ B * B = B ∧
      ∀ D ≤ S, D ≠ ⊥ → ∀ i j : X, i ∈ MulAction.fixedPoints D X →
        j ∈ MulAction.fixedPoints D X → B i j = (Fintype.card X : k)⁻¹ * W i j := by
  let c := (Fintype.card X : k)⁻¹
  let P (B : Matrix X X k) := Invariant G B ∧
    ∀ D ≤ S, D ≠ ⊥ → ∀ i j : X, i ∈ MulAction.fixedPoints D X →
      j ∈ MulAction.fixedPoints D X → B i j = c * W i j
  have mul (A B) (ha : P A) (hb : P B) : P (A * B) := by
    constructor
    · intro g i j
      rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp (MulAction.toPerm g)
        (fun l => A (g • i) l * B l (g • j))]
      exact Finset.sum_congr rfl fun l _ => congrArg₂ (· * ·) (ha.1 g i l) (hb.1 g l j)
    intro D hd hn i j fi fj
    have hp := hs.to_le hd
    rw [Matrix.mul_apply]
    calc
      _ = (Fintype.card X : k) * (c * (c * W i j)) := by
        apply sum_fixed_value hp
        · intro g l
          have h₁ := ha.1 (g : G) i l
          have h₂ := hb.1 (g : G) l j
          rw [show (g : G) • i = i from fi g] at h₁
          rw [show (g : G) • j = j from fj g] at h₂
          exact congrArg₂ (· * ·) h₁ h₂
        · intro l fl
          rw [ha.2 D hd hn i l fi fl, hb.2 D hd hn l j fl fj, mul_mul_mul_comm,
            hm D hd hn i l j fi fl fj, mul_assoc]
      _ = c * W i j := mul_inv_cancel_left₀ hx _
  let A := Matrix.of fun i j => c * W i j
  have ha : P A := ⟨fun g i j => congrArg (c * ·) (hi g i j), by intros; rfl⟩
  have he (i j) : ∃ h, A i j = c * ↑(χ h) := by
    obtain ⟨h, hh⟩ := hr i j
    exact ⟨h, congrArg (c * ·) hh⟩
  obtain ⟨B, hb, e⟩ := character_idempotent χ (Fintype.card X) P mul A ha he
  exact ⟨B, hb.1, e, hb.2⟩

end Endotrivial
