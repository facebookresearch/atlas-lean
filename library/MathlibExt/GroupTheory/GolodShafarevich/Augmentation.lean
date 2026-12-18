/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib
public import MathlibExt.RepresentationTheory.GroupAlgebraAugmentationIdeal

/-!
# The augmentation filtration of a group algebra

For a commutative ring `k` and a group `G`, let `I ⊆ k[G]` be the augmentation ideal, the
kernel of the augmentation `k[G] → k` sending every group element to `1`. This file sets up the
objects used in the proof of the Golod–Shafarevich inequality:

* `augIdeal k G`: the augmentation ideal, as a `k`-submodule of `k[G]`;
* `augPow k G n`: the `n`-th term `Iⁿ` of the augmentation filtration (with `augPow k G 0 = ⊤`);
* `relMap g`: for a family `g : ι → G` indexed by a finite set `ι`, the left `k[G]`-linear map
  `k[G]^ι → k[G]` sending the `i`-th basis vector to `g i - 1`;
* `relKer g` and `relKerGen g`: its kernel `K`, and the span of the elements `h • x - x` with
  `h ∈ G` and `x ∈ K`, which is the submodule `I K` (`relKerGen_eq_span_smul`).

When `g` generates `G`, the image of `relMap g` is `I`, and it maps `Iⁿ k[G]^ι` onto `Iⁿ⁺¹`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.GolodShafarevich

open MonoidAlgebra Submodule

variable {k : Type*} [CommRing k] {G : Type*} [Group G]

section Augmentation

variable (k G) in
/-- **Augmentation ideal.** Let $k$ be a commutative ring and $G$ a group. The augmentation ideal
$I \subseteq k[G]$ of the group algebra $k[G]$ is the kernel of the augmentation
$\varepsilon\colon k[G] \to k$, the $k$-algebra homomorphism that sends every element of $G$ to
$1$, regarded as a $k$-submodule of $k[G]$.

Source: defined here. -/
noncomputable abbrev augIdeal : Submodule k (MonoidAlgebra k G) :=
  (WantedExt.RepresentationTheory.AugmentationIdeal.augmentationIdeal G k).val.2.restrictScalars k

/-- The augmentation is the sum of the coefficients. -/
private theorem lift_one_apply (x : MonoidAlgebra k G) :
    MonoidAlgebra.lift k k G 1 x = x.coeff.sum fun _ a ↦ a := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, hx, hy, MonoidAlgebra.coeff_add]
    exact (Finsupp.sum_add_index' (fun _ ↦ rfl) fun _ _ _ ↦ rfl).symm
  | single h c => simp [MonoidAlgebra.lift_single]

theorem mem_augIdeal {x : MonoidAlgebra k G} :
    x ∈ augIdeal k G ↔ MonoidAlgebra.lift k k G 1 x = 0 := by
  rw [lift_one_apply]
  exact (WantedExt.RepresentationTheory.AugmentationIdeal.augmentationIdeal G k).property.2.2 x

theorem of_sub_one_mem_augIdeal (h : G) : of k G h - 1 ∈ augIdeal k G := by
  rw [mem_augIdeal]
  simp

theorem mul_mem_augIdeal_left (a : MonoidAlgebra k G) {x : MonoidAlgebra k G}
    (hx : x ∈ augIdeal k G) : a * x ∈ augIdeal k G := by
  rw [mem_augIdeal] at hx ⊢
  rw [map_mul, hx, mul_zero]

theorem mul_mem_augIdeal_right {x : MonoidAlgebra k G} (hx : x ∈ augIdeal k G)
    (a : MonoidAlgebra k G) : x * a ∈ augIdeal k G := by
  rw [mem_augIdeal] at hx ⊢
  rw [map_mul, hx, zero_mul]

theorem one_notMem_augIdeal [Nontrivial k] : (1 : MonoidAlgebra k G) ∉ augIdeal k G := by
  rw [mem_augIdeal]
  simp

/-- For every `x : k[G]`, the element `x - ε x • 1`, where `ε` is the augmentation, is a
`k`-linear combination of the elements `h - 1` with `h ∈ G`. -/
private theorem sub_algebraMap_mem_span (x : MonoidAlgebra k G) :
    x - algebraMap k (MonoidAlgebra k G) (MonoidAlgebra.lift k k G 1 x) ∈
      span k (Set.range fun h : G => of k G h - 1) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, add_sub_add_comm]
    exact add_mem hx hy
  | single h c =>
    have e : single h c - algebraMap k (MonoidAlgebra k G) (MonoidAlgebra.lift k k G 1 (single h c))
        = c • (of k G h - 1) := by
      rw [MonoidAlgebra.lift_single, smul_sub, smul_of, Algebra.algebraMap_eq_smul_one]
      simp
    rw [e]
    exact smul_mem _ c (subset_span (Set.mem_range_self h))

theorem augIdeal_le_span : augIdeal k G ≤ span k (Set.range fun h : G => of k G h - 1) := by
  intro x hx
  simpa [(mem_augIdeal.1 hx)] using sub_algebraMap_mem_span x

theorem augIdeal_eq_span : augIdeal k G = span k (Set.range fun h : G => of k G h - 1) :=
  le_antisymm augIdeal_le_span (span_le.2 <| by rintro _ ⟨h, rfl⟩; exact of_sub_one_mem_augIdeal h)

end Augmentation

section Filtration

variable (k G) in
/-- **Powers of the augmentation ideal.** Let $k$ be a commutative ring, $G$ a group, $n$ a natural
number and $I$ the augmentation ideal of the group algebra $k[G]$, the kernel of the $k$-algebra
homomorphism $k[G] \to k$ that sends every element of $G$ to $1$. This is the $k$-submodule
$I^n \cdot k[G]$ of $k[G]$: the $k$-span of the products $a_1 \cdots a_n b$ with
$a_1, \dots, a_n \in I$ and $b \in k[G]$. For $n = 0$ it is all of $k[G]$.

Source: defined here. -/
noncomputable def augPow (n : ℕ) : Submodule k (MonoidAlgebra k G) :=
  augIdeal k G ^ n * ⊤

@[simp]
theorem augPow_zero : augPow k G 0 = ⊤ := by
  simp [augPow]

theorem augPow_succ (n : ℕ) : augPow k G (n + 1) = augIdeal k G * augPow k G n := by
  rw [augPow, augPow, pow_succ', mul_assoc]

private theorem le_mul_top (S : Submodule k (MonoidAlgebra k G)) : S ≤ S * ⊤ := fun x hx => by
  simpa using mul_mem_mul hx (mem_top : (1 : MonoidAlgebra k G) ∈ ⊤)

theorem augIdeal_mul_top : augIdeal k G * ⊤ = augIdeal k G :=
  le_antisymm (mul_le.2 fun _ hx a _ => mul_mem_augIdeal_right hx a) (le_mul_top _)

theorem top_mul_augIdeal_le : ⊤ * augIdeal k G ≤ augIdeal k G :=
  mul_le.2 fun a _ _ hx => mul_mem_augIdeal_left a hx

@[simp]
theorem augPow_one : augPow k G 1 = augIdeal k G := by
  rw [augPow, pow_one, augIdeal_mul_top]

theorem mul_mem_augPow (a : MonoidAlgebra k G) {n : ℕ} {x : MonoidAlgebra k G}
    (hx : x ∈ augPow k G n) : a * x ∈ augPow k G n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [augPow_succ] at hx ⊢
    refine Submodule.mul_induction_on hx (fun y hy z hz => ?_) (fun u v hu hv => ?_)
    · rw [← mul_assoc]; exact mul_mem_mul (mul_mem_augIdeal_left a hy) hz
    · rw [mul_add]; exact add_mem hu hv

theorem augPow_succ_le (n : ℕ) : augPow k G (n + 1) ≤ augPow k G n := by
  rw [augPow_succ]
  exact mul_le.2 fun y _ z hz => mul_mem_augPow y hz

theorem augPow_mul_augIdeal_le (n : ℕ) : augPow k G n * augIdeal k G ≤ augPow k G (n + 1) := by
  calc augPow k G n * augIdeal k G = augIdeal k G ^ n * (⊤ * augIdeal k G) := by
        rw [augPow, mul_assoc]
    _ ≤ augIdeal k G ^ n * augIdeal k G := mul_le_mul' le_rfl top_mul_augIdeal_le
    _ = augIdeal k G ^ (n + 1) := (pow_succ _ _).symm
    _ ≤ augPow k G (n + 1) := le_mul_top _

theorem augPow_succ_eq (n : ℕ) : augPow k G (n + 1) = augIdeal k G ^ n * augIdeal k G := by
  rw [augPow, pow_succ, mul_assoc, augIdeal_mul_top]

theorem mul_mem_augPow_succ {n : ℕ} {x y : MonoidAlgebra k G} (hx : x ∈ augPow k G n)
    (hy : y ∈ augIdeal k G) : x * y ∈ augPow k G (n + 1) :=
  augPow_mul_augIdeal_le n (mul_mem_mul hx hy)

theorem mul_mem_augPow_succ' {n : ℕ} {x y : MonoidAlgebra k G} (hx : x ∈ augIdeal k G)
    (hy : y ∈ augPow k G n) : x * y ∈ augPow k G (n + 1) := by
  rw [augPow_succ]
  exact mul_mem_mul hx hy

end Filtration

section RelationMap

variable {ι : Type*}

variable (k ι) in
/-- **Powers of the augmentation ideal in a product of copies of the group algebra.** Let $k$ be
a commutative ring, $G$ a group, $\iota$ a set, $n$ a natural number and $I$ the augmentation ideal
of the group algebra $k[G]$, the kernel of the $k$-algebra homomorphism $k[G] \to k$ that sends
every element of $G$ to $1$. Let $I^n \cdot k[G]$ be the $k$-span of the products
$a_1 \cdots a_n b$ with $a_1, \dots, a_n \in I$ and $b \in k[G]$ (all of $k[G]$ for $n = 0$). This
is the $k$-submodule of $k[G]^\iota$, the $k$-module of all families $(x_i)_{i \in \iota}$ of
elements of $k[G]$, of the families with $x_i \in I^n \cdot k[G]$ for every $i \in \iota$.

Source: defined here. -/
noncomputable def augPowPi (n : ℕ) : Submodule k (ι → MonoidAlgebra k G) :=
  Submodule.pi Set.univ fun _ : ι => augPow k G n

theorem mem_augPowPi {n : ℕ} {x : ι → MonoidAlgebra k G} :
    x ∈ augPowPi k ι n ↔ ∀ i, x i ∈ augPow k G n := by
  simp [augPowPi, Submodule.mem_pi]

@[simp]
theorem augPowPi_zero : augPowPi k ι 0 = (⊤ : Submodule k (ι → MonoidAlgebra k G)) := by
  ext x
  simp [mem_augPowPi]

theorem smul_mem_augPowPi (a : MonoidAlgebra k G) {n : ℕ} {x : ι → MonoidAlgebra k G}
    (hx : x ∈ augPowPi k ι n) : a • x ∈ augPowPi k ι n :=
  mem_augPowPi.2 fun i => mul_mem_augPow a (mem_augPowPi.1 hx i)

theorem smul_mem_augPowPi_succ {a : MonoidAlgebra k G} (ha : a ∈ augIdeal k G) {n : ℕ}
    {x : ι → MonoidAlgebra k G} (hx : x ∈ augPowPi k ι n) : a • x ∈ augPowPi k ι (n + 1) :=
  mem_augPowPi.2 fun i => mul_mem_augPow_succ' ha (mem_augPowPi.1 hx i)

variable [Fintype ι]

/-- **Relation map of a family of group elements.** Let $k$ be a commutative ring, $G$ a group
and $(g_i)_{i \in \iota}$ a family of elements of $G$ indexed by a finite set $\iota$. This is the
$k$-linear map $\varphi\colon k[G]^\iota \to k[G]$ from the $k$-module of families
$x = (x_i)_{i \in \iota}$ of elements of the group algebra $k[G]$, given by
$\varphi(x) = \sum_{i \in \iota} x_i \, (g_i - 1)$.

Source: defined here. -/
noncomputable def relMap (g : ι → G) : (ι → MonoidAlgebra k G) →ₗ[k] MonoidAlgebra k G :=
  ∑ i, LinearMap.mulRight k (of k G (g i) - 1) ∘ₗ LinearMap.proj i

theorem relMap_apply (g : ι → G) (x : ι → MonoidAlgebra k G) :
    relMap g x = ∑ i, x i * (of k G (g i) - 1) := by
  simp [relMap]

theorem relMap_smul (g : ι → G) (a : MonoidAlgebra k G) (x : ι → MonoidAlgebra k G) :
    relMap g (a • x) = a * relMap g x := by
  simp [relMap_apply, Finset.mul_sum, mul_assoc]

theorem relMap_single [DecidableEq ι] (g : ι → G) (i : ι) (a : MonoidAlgebra k G) :
    relMap g (Pi.single i a) = a * (of k G (g i) - 1) := by
  rw [relMap_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem range_relMap_le (g : ι → G) : LinearMap.range (relMap (k := k) g) ≤ augIdeal k G := by
  rintro _ ⟨x, rfl⟩
  rw [relMap_apply]
  exact sum_mem fun i _ => mul_mem_augIdeal_left _ (of_sub_one_mem_augIdeal _)

theorem augIdeal_le_range_relMap (g : ι → G) (hg : Subgroup.closure (Set.range g) = ⊤) :
    augIdeal k G ≤ LinearMap.range (relMap (k := k) g) := by
  classical
  refine augIdeal_le_span.trans (span_le.2 ?_)
  rintro _ ⟨h, rfl⟩
  have hh : h ∈ Subgroup.closure (Set.range g) := hg ▸ Subgroup.mem_top h
  induction hh using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨Pi.single i 1, by rw [relMap_single, one_mul]⟩
  | one => exact ⟨0, by dsimp only; rw [map_zero, map_one, sub_self]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨z, hz⟩ := hy
    obtain ⟨w, hw⟩ := hx
    dsimp only at hz hw ⊢
    refine ⟨of k G x • z + w, ?_⟩
    rw [map_add, relMap_smul, hz, hw, map_mul]
    noncomm_ring
  | inv x _ hx =>
    obtain ⟨w, hw⟩ := hx
    dsimp only at hw ⊢
    refine ⟨-(of k G x⁻¹ • w), ?_⟩
    rw [map_neg, relMap_smul, hw, mul_sub, ← map_mul, inv_mul_cancel, map_one]
    simp

theorem range_relMap (g : ι → G) (hg : Subgroup.closure (Set.range g) = ⊤) :
    LinearMap.range (relMap (k := k) g) = augIdeal k G :=
  le_antisymm (range_relMap_le g) (augIdeal_le_range_relMap g hg)

theorem map_relMap_augPowPi (g : ι → G) (hg : Subgroup.closure (Set.range g) = ⊤) (n : ℕ) :
    (augPowPi k ι n).map (relMap g) = augPow k G (n + 1) := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    rw [relMap_apply]
    exact sum_mem fun i _ =>
      mul_mem_augPow_succ (mem_augPowPi.1 hx i) (of_sub_one_mem_augIdeal _)
  · rw [augPow_succ_eq]
    refine mul_le.2 fun x hx y hy => ?_
    obtain ⟨z, rfl⟩ := augIdeal_le_range_relMap g hg hy
    refine ⟨x • z, mem_augPowPi.2 fun i => ?_, relMap_smul g x z⟩
    simpa [augPow] using mul_mem_mul hx (mem_top : z i ∈ ⊤)

/-- **Kernel of the relation map.** Let $k$ be a commutative ring, $G$ a group and
$(g_i)_{i \in \iota}$ a family of elements of $G$ indexed by a finite set $\iota$. This is the
$k$-submodule $K$ of $k[G]^\iota$ of the families $x = (x_i)_{i \in \iota}$ of elements of the
group algebra $k[G]$ with $\sum_{i \in \iota} x_i \, (g_i - 1) = 0$.

Source: defined here. -/
noncomputable abbrev relKer (g : ι → G) : Submodule k (ι → MonoidAlgebra k G) :=
  LinearMap.ker (relMap g)

theorem smul_mem_relKer (g : ι → G) (a : MonoidAlgebra k G) {x : ι → MonoidAlgebra k G}
    (hx : x ∈ relKer (k := k) g) : a • x ∈ relKer (k := k) g := by
  rw [LinearMap.mem_ker] at hx ⊢
  rw [relMap_smul, hx, mul_zero]

/-- **Span of the differences $hx - x$ of relations.** Let $k$ be a commutative ring, $G$ a
group, $(g_i)_{i \in \iota}$ a family of elements of $G$ indexed by a finite set $\iota$, and
$K \subseteq k[G]^\iota$ the $k$-submodule of the families $x = (x_i)_{i \in \iota}$ of elements of
the group algebra $k[G]$ with $\sum_{i \in \iota} x_i \, (g_i - 1) = 0$. This is the $k$-span of
the families $hx - x$ with $h \in G$ and $x \in K$, where $hx = (h x_i)_{i \in \iota}$ multiplies
every entry of $x$ on the left by $h$.

Source: defined here. -/
noncomputable def relKerGen (g : ι → G) : Submodule k (ι → MonoidAlgebra k G) :=
  span k {y | ∃ h : G, ∃ x ∈ relKer (k := k) g, y = of k G h • x - x}

theorem relKerGen_le (g : ι → G) : relKerGen (k := k) g ≤ relKer g := by
  refine span_le.2 ?_
  rintro _ ⟨h, x, hx, rfl⟩
  exact sub_mem (smul_mem_relKer g _ hx) hx

/-- **Product generators of the span of the differences $hx - x$ of relations.** Let $k$ be a
commutative ring, $G$ a group, $(g_i)_{i \in \iota}$ a family of elements of $G$ indexed by a finite
set $\iota$, $I$ the augmentation ideal of the group algebra $k[G]$, the kernel of the $k$-algebra
homomorphism $k[G] \to k$ that sends every element of $G$ to $1$, and $K \subseteq k[G]^\iota$ the
$k$-submodule of the families $x = (x_i)_{i \in \iota}$ with
$\sum_{i \in \iota} x_i \, (g_i - 1) = 0$. Then the $k$-span of the families $hx - x$ with
$h \in G$ and $x \in K$ equals the $k$-span of the families $ax$ with $a \in I$ and $x \in K$, where
$hx$ and $ax$ multiply every entry of $x$ on the left.

Source: proved here. -/
theorem relKerGen_eq_span_smul (g : ι → G) :
    relKerGen (k := k) g =
      span k {y | ∃ a ∈ augIdeal k G, ∃ x ∈ relKer (k := k) g, y = a • x} := by
  apply le_antisymm
  · refine span_le.2 ?_
    rintro _ ⟨h, x, hx, rfl⟩
    refine subset_span ⟨of k G h - 1, of_sub_one_mem_augIdeal h, x, hx, ?_⟩
    rw [sub_smul, one_smul]
  · refine span_le.2 ?_
    rintro _ ⟨a, ha, x, hx, rfl⟩
    rw [augIdeal_eq_span] at ha
    induction ha using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨h, rfl⟩ := hb
      rw [sub_smul, one_smul]
      exact subset_span ⟨h, x, hx, rfl⟩
    | zero => rw [zero_smul]; exact zero_mem _
    | add b c _ _ hb hc => rw [add_smul]; exact add_mem hb hc
    | smul c b _ hb => rw [smul_assoc]; exact smul_mem _ c hb

end RelationMap

end MathlibExt.GroupTheory.GolodShafarevich
