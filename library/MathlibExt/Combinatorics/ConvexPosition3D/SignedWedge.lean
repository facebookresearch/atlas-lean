/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ConvexPosition3D.WedgeDichotomy
import Mathlib.Tactic.Ring

/-!
# Copies of a wedge with permuted, translated and rescaled coordinates

The regularity and injectivity of the chosen coordinates survive each of these operations.
-/

namespace MathlibExt.Combinatorics.ConvexPosition3D

open Set
open scoped Affine
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Form" => Space →ᵃ[ℝ] ℝ

private theorem regular_rescale {A : Type*} {u : A → Space} {F G : Form} (h : RegularPair u F G)
    {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) (b : ℝ) :
    RegularPair u (s • F - AffineMap.const ℝ Space b) (t • G - AffineMap.const ℝ Space b) := by
  intro i j k hij hik hjk heq
  apply h i j k hij hik hjk
  apply mul_left_cancel₀ (mul_ne_zero hs ht)
  change (s * F (u j) - b - (s * F (u i) - b)) * (t * G (u k) - b - (t * G (u j) - b)) =
    (t * G (u j) - b - (t * G (u i) - b)) * (s * F (u k) - b - (s * F (u j) - b)) at heq
  linear_combination heq

/-- **Signed wedge.** Given three affine coordinates $g$, an index permutation $p$, nonzero
scale factors $s_i$ and a threshold $b$, the wedge consists of the points $z$ for which
$s_i g_{p(i)}(z)\ge b$ for all three indices. The formula also defines the set for arbitrary
index maps or zero scale factors. -/
@[expose] public def signedWedge (g : Fin 3 → Form) (p : Fin 3 → Fin 3) (s : Fin 3 → ℝ)
    (b : ℝ) : Set Space := {z | ∀ i, b ≤ s i * g (p i) z}

/-- **Convexity of a signed wedge.** The intersection of the three closed affine inequalities
$s_i g_{p(i)}\ge b$ in real three-space is convex. -/
public theorem convex_signedWedge (g : Fin 3 → Form) (p : Fin 3 → Fin 3) (s : Fin 3 → ℝ) (b : ℝ) :
    Convex ℝ (signedWedge g p s b) := by
  have heq : signedWedge g p s b = ⋂ i, (s i • g (p i)) ⁻¹' Ici b := by ext; simp [signedWedge]
  rw [heq]
  exact convex_iInter fun _ ↦ (convex_Ici b).affine_preimage _

/-- **Cap extraction in a signed wedge.** Let $(u_x)_{x\in A}$ be a family in real three-space
with arbitrary index type $A$. Each of its three affine coordinates is injective on $A$, and
each pair maps triples of distinct indices to noncollinear points. Permute the coordinates and
rescale them by nonzero scalars. Let $P$ require all three resulting values to be at least
$b>0$, and suppose the first two are nonpositive throughout the family. If a finite subset
$S\subseteq A$ has more than $\binom{a+n}{a}^3$ members and the line through $u_x,u_y$ misses
$P$ for every distinct $x,y\in S$, then the family contains an $a$-point $P$-cap or $n$ points
in convex position. -/
public theorem signed_wedge_dichotomy {A : Type*} (u : A → Space) (g : Fin 3 → Form)
    (hi : ∀ i, Function.Injective (g i ∘ u)) (hg : ∀ i j, i ≠ j → RegularPair u (g i) (g j))
    (p : Fin 3 → Fin 3) (hp : Function.Injective p) (s : Fin 3 → ℝ) (hs : ∀ i, s i ≠ 0)
    {b : ℝ} (hb : 0 < b) (hneg : ∀ z, s 0 * g (p 0) (u z) ≤ 0 ∧ s 1 * g (p 1) (u z) ≤ 0)
    (S : Finset A) (hf : (S : Set A).Pairwise fun x y ↦
      Disjoint (line[ℝ, u x, u y] : Set Space) (signedWedge g p s b))
    (a n : ℕ) (hc : (a + n).choose a ^ 3 < S.card) :
    HasCap (range u) (signedWedge g p s b) a ∨ HasConvex (range u) n := by
  let F (i : Fin 3) := s i • g (p i) - AffineMap.const ℝ Space b
  have ev (i z) : F i z = s i * g (p i) z - b := rfl
  let v (i : S) := u i
  have hsub : range v ⊆ range u := fun _ ⟨i, h⟩ ↦ ⟨i, h⟩
  obtain h | h := wedge_dichotomy v F hb (fun z ↦ by simpa [ev, v] using hneg z)
    (fun i x y h ↦ Subtype.ext (hi _ (mul_left_cancel₀ (hs i) (sub_left_inj.mp h)))) (by
      intro i j hij x y z hxy hxz hyz
      exact regular_rescale (hg _ _ (hp.ne hij)) (hs i) (hs j) b x.val y.val z.val
        (Subtype.val_injective.ne hxy) (Subtype.val_injective.ne hxz)
        (Subtype.val_injective.ne hyz))
    (by
      rintro x y hne ⟨t, ht⟩
      apply Set.disjoint_left.mp (hf x.property y.property (Subtype.val_injective.ne hne))
        (AffineMap.lineMap_mem_affineSpan_pair t _ _)
      exact fun i ↦ sub_nonneg.mp (ht i)) a n (by simpa using hc)
  · exact Or.inl (h.mono hsub (fun z hz i ↦ sub_nonneg.mpr (hz i)))
  · exact Or.inr (h.mono hsub)

end MathlibExt.Combinatorics.ConvexPosition3D
