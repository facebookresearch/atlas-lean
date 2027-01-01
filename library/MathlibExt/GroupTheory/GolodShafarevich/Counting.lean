/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.GolodShafarevich.Augmentation

/-!
# The counting inequality for the augmentation filtration

Let `G` be a finite group, `k` a field, `g : ι → G` a generating family indexed by a finite set
`ι`, `φ = relMap g` and
`K = ker φ`. Suppose every element of `K` has its entries in the augmentation ideal `I`, and that
`l : Fin m → k[G]^ι` are elements of `K` which span `K` modulo `I K` (the subspace
`relKerGen g`).
Writing `b n = dim_k (k[G] / Iⁿ)` (as `finrank k[G] - finrank Iⁿ`), this file proves
`d * b (n + 1) + b 1 ≤ b (n + 2) + m * b n`, where `d` is the cardinality of `ι`.

Since `φ` maps `Iⁿ⁺¹ k[G]^ι` onto `Iⁿ⁺²` with kernel `K ∩ Iⁿ⁺¹ k[G]^ι`, and `φ` maps `k[G]^ι`
onto `I` with kernel `K`, the image of `K` in `k[G]^ι / Iⁿ⁺¹ k[G]^ι` has dimension
`d * b (n + 1) + b 1 - b (n + 2)`. That image lies in the image of the
`k[G]`-span of the `l j`, because `K ⊆ span l + I K` gives `K ⊆ (k[G]-span of l) + Iⁿ⁺¹ k[G]^ι`;
and the map `k[G]^m → k[G]^ι / Iⁿ⁺¹ k[G]^ι`, `e_j ↦ l j`, kills `Iⁿ k[G]^m` since each `l j` lies
in `I k[G]^ι`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.GolodShafarevich

open MonoidAlgebra Submodule Module

variable {k : Type*} [Field k] {G : Type*} [Group G]

/-- For a linear map `f` and a subspace `S` of a finite-dimensional space, the dimensions of
`f(S)` and of `S ∩ ker f` add up to the dimension of `S`. -/
private theorem finrank_map_add_finrank_inf_ker {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k V] (f : V →ₗ[k] W) (S : Submodule k V) :
    finrank k (S.map f) + finrank k (S ⊓ LinearMap.ker f : Submodule k V) = finrank k S := by
  have h := LinearMap.lift_rank_map_add_rank_inf_ker f S
  rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank, ← Module.finrank_eq_rank] at h
  simp only [Cardinal.lift_natCast] at h
  exact_mod_cast h

/-- **Spanning a subspace modulo a smaller one.** Let $k$ be a field, $V$ a finite-dimensional
vector space over $k$, and $W \subseteq K$ subspaces of $V$. Then there are a natural number $m$
and vectors $l_1, \dots, l_m \in K$ (none when $m = 0$) such that $K$ is contained in the sum of
$W$ and the span of $l_1, \dots, l_m$, and $\dim_k W + m = \dim_k K$.

Source: proved here. -/
theorem exists_fin_span_sup_eq {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {K W : Submodule k V} (hWK : W ≤ K) :
    ∃ (m : ℕ) (l : Fin m → V), (∀ j, l j ∈ K) ∧ K ≤ span k (Set.range l) ⊔ W ∧
      finrank k W + m = finrank k K := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (W.comap K.subtype)
  let bC := Module.finBasis k C
  refine ⟨finrank k C, fun j => ((bC j : K) : V), fun j => (bC j : K).2, ?_, ?_⟩
  · intro x hx
    obtain ⟨w, hw, c, hc, hwc⟩ := Submodule.mem_sup.1
      (hC.sup_eq_top ▸ Submodule.mem_top : (⟨x, hx⟩ : K) ∈ W.comap K.subtype ⊔ C)
    have hx' : x = (w : V) + (c : V) := by
      rw [← Submodule.coe_add, hwc]
    have hc' : (c : V) = ∑ j, bC.repr ⟨c, hc⟩ j • ((bC j : K) : V) := by
      have e := congrArg (fun y : C => ((y : K) : V)) (bC.sum_repr ⟨c, hc⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at e
      exact e.symm
    rw [hx', add_comm, hc']
    exact Submodule.add_mem_sup
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
      hw
  · rw [← Submodule.finrank_add_eq_of_isCompl hC, (comapSubtypeEquivOfLe hWK).finrank_eq]

section Pi

variable {ι : Type*} [Fintype ι]

/-- For a finite group `G`, the dimension of `Iⁿ k[G]^ι` is `|ι|` times the dimension
of `Iⁿ`. -/
private theorem finrank_augPowPi [Finite G] (n : ℕ) :
    finrank k (augPowPi k ι n : Submodule k (ι → MonoidAlgebra k G)) =
      Fintype.card ι * finrank k (augPow k G n) := by
  let Φ : (ι → augPow k G n) →ₗ[k] (ι → MonoidAlgebra k G) :=
    LinearMap.pi fun i => (augPow k G n).subtype ∘ₗ LinearMap.proj i
  have hinj : Function.Injective Φ := by
    intro x y hxy
    funext i
    exact Subtype.ext (congr_fun hxy i)
  have hrange : LinearMap.range Φ = augPowPi k ι n := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact mem_augPowPi.2 fun i => (y i).2
    · intro hx
      exact ⟨fun i => ⟨x i, mem_augPowPi.1 hx i⟩, rfl⟩
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi_fintype]
  simp

omit [Group G] in
private theorem finrank_pi_monoidAlgebra [Finite G] :
    finrank k (ι → MonoidAlgebra k G) = Fintype.card ι * finrank k (MonoidAlgebra k G) := by
  rw [Module.finrank_pi_fintype]
  simp

end Pi

variable {ι : Type*} {m : ℕ}

/-- The `k`-linear map `k[G]^m → k[G]^ι` sending `y` to `∑ j, y j • l j`. -/
private noncomputable def combMap (l : Fin m → ι → MonoidAlgebra k G) :
    (Fin m → MonoidAlgebra k G) →ₗ[k] (ι → MonoidAlgebra k G) where
  toFun y := ∑ j, y j • l j
  map_add' y z := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c y := by simp [Finset.smul_sum, smul_assoc]

private theorem combMap_apply (l : Fin m → ι → MonoidAlgebra k G) (y : Fin m → MonoidAlgebra k G) :
    combMap l y = ∑ j, y j • l j :=
  rfl

private theorem smul_combMap (l : Fin m → ι → MonoidAlgebra k G) (a : MonoidAlgebra k G)
    (y : Fin m → MonoidAlgebra k G) : a • combMap l y = combMap l (a • y) := by
  simp [combMap_apply, Finset.smul_sum, mul_smul]

private theorem span_range_le_range_combMap (l : Fin m → ι → MonoidAlgebra k G) :
    span k (Set.range l) ≤ LinearMap.range (combMap l) := by
  classical
  refine span_le.2 ?_
  rintro _ ⟨j, rfl⟩
  refine ⟨Pi.single j 1, ?_⟩
  rw [combMap_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · simp

/-- If each `l j` lies in `I k[G]^ι`, then `combMap l` maps `Iⁿ k[G]^m` into `Iⁿ⁺¹ k[G]^ι`. -/
private theorem combMap_mem_augPowPi_succ (l : Fin m → ι → MonoidAlgebra k G)
    (hl : ∀ j, l j ∈ augPowPi k ι 1) {n : ℕ}
    {y : Fin m → MonoidAlgebra k G} (hy : y ∈ augPowPi k (Fin m) n) :
    combMap l y ∈ augPowPi k ι (n + 1) := by
  rw [combMap_apply]
  refine sum_mem fun j _ => mem_augPowPi.2 fun i => ?_
  have h1 := mem_augPowPi.1 (hl j) i
  rw [augPow_one] at h1
  exact mul_mem_augPow_succ (mem_augPowPi.1 hy j) h1

variable [Fintype ι] (g : ι → G) (l : Fin m → ι → MonoidAlgebra k G)

/-- If `K ⊆ span l + I K`, then `K ⊆ (k[G]-span of l) + Iⁿ k[G]^ι` for every `n`. -/
private theorem relKer_le_range_combMap_sup
    (hKl : relKer (k := k) g ≤ span k (Set.range l) ⊔ relKerGen g)
    (n : ℕ) : relKer (k := k) g ≤ LinearMap.range (combMap l) ⊔ augPowPi k ι n := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine hKl.trans (sup_le ((span_range_le_range_combMap l).trans le_sup_left) ?_)
    refine span_le.2 ?_
    rintro _ ⟨h, x, hx, rfl⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_sup.1 (ih hx)
    have e : of k G h • (u + v) - (u + v) = (of k G h - 1) • u + (of k G h - 1) • v := by
      simp only [sub_smul, one_smul, smul_add]
      abel
    rw [SetLike.mem_coe, e]
    refine add_mem (mem_sup_left ?_) (mem_sup_right ?_)
    · obtain ⟨y, rfl⟩ := hu
      rw [smul_combMap]
      exact LinearMap.mem_range_self _ _
    · exact smul_mem_augPowPi_succ (of_sub_one_mem_augIdeal h) hv

/-- **Counting inequality for the augmentation filtration.** Let $k$ be a field, $G$ a finite
group, $I$ the augmentation ideal of the group algebra $k[G]$, the kernel of the $k$-algebra
homomorphism $k[G] \to k$ that sends every element of $G$ to $1$, and $(g_i)_{i \in \iota}$ a
family of elements of $G$, indexed by a finite set $\iota$, that generates $G$. For a natural
number $n$ write $I^n \cdot k[G]$ for the $k$-span of the products $a_1 \cdots a_n b$ with
$a_1, \dots, a_n \in I$ and $b \in k[G]$ (all of $k[G]$ for $n = 0$). Let $K \subseteq k[G]^\iota$
be the $k$-submodule of the families $x = (x_i)_{i \in \iota}$ of elements of $k[G]$ with
$\sum_{i \in \iota} x_i \, (g_i - 1) = 0$, and suppose that every entry of every element of $K$
lies in $I \cdot k[G]$. Let $m$ be a natural number and $l_1, \dots, l_m \in K$ such that $K$ is
contained in the sum of the $k$-span of $l_1, \dots, l_m$ and the $k$-span of the families
$hx - x$ with $h \in G$ and $x \in K$, where $hx = (h x_i)_{i \in \iota}$. Write
$N = \dim_k k[G]$ and $b_n = N - \dim_k (I^n \cdot k[G])$, with subtraction of natural numbers
truncated at $0$. Then $|\iota| \, b_{n+1} + b_1 \le b_{n+2} + m \, b_n$ for every natural number
$n$.

Source: proved here. -/
theorem card_mul_add_le [Finite G] (hg : Subgroup.closure (Set.range g) = ⊤)
    (hK : relKer (k := k) g ≤ augPowPi k ι 1) (hlK : ∀ j, l j ∈ relKer (k := k) g)
    (hKl : relKer (k := k) g ≤ span k (Set.range l) ⊔ relKerGen g) (n : ℕ) :
    Fintype.card ι * (finrank k (MonoidAlgebra k G) - finrank k (augPow k G (n + 1))) +
        (finrank k (MonoidAlgebra k G) - finrank k (augPow k G 1)) ≤
      (finrank k (MonoidAlgebra k G) - finrank k (augPow k G (n + 2))) +
        m * (finrank k (MonoidAlgebra k G) - finrank k (augPow k G n)) := by
  set N := finrank k (MonoidAlgebra k G)
  set K := relKer (k := k) g
  set J : Submodule k (ι → MonoidAlgebra k G) := augPowPi k ι (n + 1)
  set π := J.mkQ
  set ψ := π ∘ₗ combMap l
  -- the image of `K` in `k[G]^ι / J` lies in the range of `ψ`
  have hKmap : K.map π ≤ LinearMap.range ψ := by
    have h1 := map_mono (f := π) (relKer_le_range_combMap_sup g l hKl (n + 1))
    rw [Submodule.map_sup, Submodule.mkQ_map_self, sup_bot_eq] at h1
    rwa [LinearMap.range_comp]
  have hJ' : augPowPi k (Fin m) n ≤ LinearMap.ker ψ := by
    intro y hy
    rw [LinearMap.mem_ker, LinearMap.comp_apply, mkQ_apply, Quotient.mk_eq_zero]
    exact combMap_mem_augPowPi_succ l (fun j => hK (hlK j)) hy
  have E1 := LinearMap.finrank_range_add_finrank_ker (relMap (k := k) g)
  rw [range_relMap g hg, finrank_pi_monoidAlgebra] at E1
  have E2 := finrank_map_add_finrank_inf_ker (relMap (k := k) g) J
  rw [map_relMap_augPowPi g hg, finrank_augPowPi] at E2
  have E3 := finrank_map_add_finrank_inf_ker π K
  rw [ker_mkQ, inf_comm] at E3
  have E4 := finrank_mono hKmap
  have E5 := LinearMap.finrank_range_add_finrank_ker ψ
  rw [finrank_pi_monoidAlgebra, Fintype.card_fin] at E5
  have E6 := finrank_mono hJ'
  rw [finrank_augPowPi, Fintype.card_fin] at E6
  have a0 : finrank k (augPow k G n) ≤ N := finrank_le _
  have a1 : finrank k (augPow k G 1) ≤ N := finrank_le _
  have a2 : finrank k (augPow k G (n + 1)) ≤ N := finrank_le _
  have a3 : finrank k (augPow k G (n + 2)) ≤ N := finrank_le _
  rw [augPow_one] at a1 ⊢
  zify [a0, a1, a2, a3] at E1 E2 E3 E4 E5 E6 ⊢
  nlinarith

end MathlibExt.GroupTheory.GolodShafarevich
