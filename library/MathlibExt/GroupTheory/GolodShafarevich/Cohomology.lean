/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib
public import MathlibExt.GroupTheory.GolodShafarevich.Augmentation

/-!
# The relation module and the second cohomology group

Let `k` be a field, `G` a finite group and `g : ι → G` a finite generating family. Write
`K = relKer g` for the kernel of `relMap g : k[G]^ι → k[G]` and `W = relKerGen g` for the
subspace `I K` spanned by the elements `h • x - x` with `h ∈ G` and `x ∈ K`. This file proves
that, when every entry of every element of `K` lies in the augmentation ideal,
`dim K ≤ dim W + dim H²(G, k)`.

The proof attaches to every functional `f` on `k[G]^ι` vanishing on `W` the cohomology class of
the `2`-cocycle `(a, b) ↦ f (a • σ b - σ (a * b) + σ a)`, where `σ h` is a fixed preimage of
`h - 1` under `relMap g`. If this class vanishes, a 1-cochain `u` with `du` equal to the cocycle
yields a `G`-invariant functional on `k[G]^ι` that agrees with `f` on `K`; since the entries of
the elements of `K` lie in the augmentation ideal, such a functional vanishes on `K`. So the
functionals on `k[G]^ι ⧸ W` with vanishing class restrict to zero on `K`, and counting
dimensions gives the inequality.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.GolodShafarevich

open MonoidAlgebra Submodule groupCohomology

universe u

section Cocycle

variable {k G : Type u} [Field k] [Group G] {ι : Type*} [Fintype ι] {g : ι → G}
  {σ : G → ι → MonoidAlgebra k G}

/-- The element `a • σ b - σ (a * b) + σ a` of `k[G]^ι`. -/
private noncomputable def relVec (σ : G → ι → MonoidAlgebra k G) (a b : G) :
    ι → MonoidAlgebra k G :=
  of k G a • σ b - σ (a * b) + σ a

private theorem relVec_mem (hσ : ∀ h, relMap g (σ h) = of k G h - 1) (a b : G) :
    relVec σ a b ∈ relKer (k := k) g := by
  rw [LinearMap.mem_ker, relVec, map_add, map_sub, relMap_smul, hσ, hσ, hσ, map_mul]
  noncomm_ring

omit [Fintype ι] in
private theorem relVec_cocycle (a b c : G) :
    of k G a • relVec σ b c - relVec σ (a * b) c + relVec σ a (b * c) - relVec σ a b = 0 := by
  simp only [relVec, smul_add, smul_sub, map_mul, mul_smul, mul_assoc]
  abel

private theorem apply_smul_eq {f : Module.Dual k (ι → MonoidAlgebra k G)}
    (hf : f ∈ (relKerGen (k := k) g).dualAnnihilator) (a : G) {y : ι → MonoidAlgebra k G}
    (hy : y ∈ relKer (k := k) g) : f (of k G a • y) = f y := by
  have := (mem_dualAnnihilator f).1 hf _ (subset_span ⟨a, y, hy, rfl⟩)
  rwa [map_sub, sub_eq_zero] at this

/-- The `k`-linear map sending a functional `f` on `k[G]^ι` to the cochain
`(a, b) ↦ f (relVec σ a b)`. -/
private noncomputable def cochainMap (σ : G → ι → MonoidAlgebra k G) :
    Module.Dual k (ι → MonoidAlgebra k G) →ₗ[k] (G × G → k) :=
  LinearMap.pi fun p => Module.Dual.eval k _ (relVec σ p.1 p.2)

omit [Fintype ι] in
private theorem cochainMap_apply (f : Module.Dual k (ι → MonoidAlgebra k G)) (a b : G) :
    cochainMap σ f (a, b) = f (relVec σ a b) :=
  rfl

private theorem cochainMap_mem (hσ : ∀ h, relMap g (σ h) = of k G h - 1)
    {f : Module.Dual k (ι → MonoidAlgebra k G)}
    (hf : f ∈ (relKerGen (k := k) g).dualAnnihilator) :
    cochainMap σ f ∈ cocycles₂ (Rep.trivial k G k) := by
  rw [mem_cocycles₂_def]
  intro a b c
  have h0 := congrArg f (relVec_cocycle (σ := σ) a b c)
  rw [map_zero, map_sub, map_add, map_sub, apply_smul_eq hf a (relVec_mem hσ b c)] at h0
  exact h0

private theorem dualMap_mkQ_mem
    (f : Module.Dual k ((ι → MonoidAlgebra k G) ⧸ relKerGen (k := k) g)) :
    (relKerGen (k := k) g).mkQ.dualMap f ∈ (relKerGen (k := k) g).dualAnnihilator :=
  (mem_dualAnnihilator _).2 fun w hw => by
    rw [LinearMap.dualMap_apply, mkQ_apply, (Quotient.mk_eq_zero _).2 hw, map_zero]

/-- The `k`-linear map from the functionals on `k[G]^ι ⧸ relKerGen g` to `H²(G, k)`, sending `f`
to the class of the cocycle `cochainMap σ (f ∘ mkQ)`. -/
private noncomputable def theta (hσ : ∀ h, relMap g (σ h) = of k G h - 1) :
    Module.Dual k ((ι → MonoidAlgebra k G) ⧸ relKerGen (k := k) g) →ₗ[k]
      H2 (Rep.trivial k G k) :=
  (H2π (Rep.trivial k G k)).hom ∘ₗ
    LinearMap.codRestrict (cocycles₂ (Rep.trivial k G k))
      (cochainMap σ ∘ₗ (relKerGen (k := k) g).mkQ.dualMap) fun f =>
        cochainMap_mem hσ (dualMap_mkQ_mem f)

/-- Assume `relMap g (σ h) = of k G h - 1` for all `h`, with `σ 1 = 0`, and that every entry of
every element of `relKer g` lies in the augmentation ideal. If the cocycle `cochainMap σ f` of a
functional `f` vanishing on `relKerGen g` is the coboundary of `u`, then `f` vanishes on
`relKer g`. -/
private theorem apply_eq_zero_of_coboundary (hσ : ∀ h, relMap g (σ h) = of k G h - 1)
    (hσ1 : σ 1 = 0) (hK : relKer (k := k) g ≤ augPowPi k ι 1)
    {f : Module.Dual k (ι → MonoidAlgebra k G)}
    (hf : f ∈ (relKerGen (k := k) g).dualAnnihilator) (u : G → k)
    (hu : ∀ a b, u b - u (a * b) + u a = f (relVec σ a b)) {y : ι → MonoidAlgebra k G}
    (hy : y ∈ relKer (k := k) g) : f y = 0 := by
  classical
  set s := (MonoidAlgebra.basis G k).constr k σ
  set v := (MonoidAlgebra.basis G k).constr k u
  have hs (h : G) : s (of k G h) = σ h := by
    simpa using (MonoidAlgebra.basis G k).constr_basis k σ h
  have hv (h : G) : v (of k G h) = u h := by
    simpa using (MonoidAlgebra.basis G k).constr_basis k u h
  have hu1 : u 1 = 0 := by
    simpa [relVec, hσ1] using hu 1 1
  have hφs (p : MonoidAlgebra k G) :
      relMap g (s p) = p - algebraMap k _ (MonoidAlgebra.lift k k G 1 p) := by
    have : relMap g ∘ₗ s = LinearMap.id - (Algebra.linearMap k (MonoidAlgebra k G)) ∘ₗ
        (MonoidAlgebra.lift k k G 1).toLinearMap :=
      (MonoidAlgebra.basis G k).ext fun h => by
        rw [LinearMap.comp_apply, Module.Basis.constr_basis, hσ]
        simp [MonoidAlgebra.one_def]
    exact LinearMap.congr_fun this p
  have key (a : G) (p : MonoidAlgebra k G) (hp : p ∈ augIdeal k G) :
      f (of k G a • s p - s (of k G a * p)) + v (of k G a * p) = v p := by
    rw [augIdeal_eq_span] at hp
    induction hp using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨h, rfl⟩ := hx
      have e1 : s (of k G h - 1) = σ h := by
        rw [map_sub, hs, ← map_one (of k G), hs, hσ1, sub_zero]
      have e2 : of k G a * (of k G h - 1) = of k G (a * h) - of k G a := by
        rw [mul_sub, mul_one, map_mul]
      have e3 : of k G a • σ h - s (of k G (a * h) - of k G a) = relVec σ a h := by
        rw [map_sub, hs, hs, relVec]
        abel
      dsimp only
      rw [e2, e1, e3, ← hu, map_sub, map_sub, hv, hv, hv, ← map_one (of k G), hv, hu1]
      ring
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [mul_add, map_add, smul_add, map_sub] at hx hy ⊢
      linear_combination hx + hy
    | smul c x _ hx =>
      simp only [mul_smul_comm, map_smul, smul_comm (of k G a) c, map_sub, smul_eq_mul] at hx ⊢
      linear_combination c * hx
  set F : Module.Dual k (ι → MonoidAlgebra k G) :=
    f ∘ₗ (LinearMap.id - s ∘ₗ relMap g) + v ∘ₗ relMap g
  have hF_apply (z : ι → MonoidAlgebra k G) :
      F z = f (z - s (relMap g z)) + v (relMap g z) := rfl
  have hF_of (a : G) (z : ι → MonoidAlgebra k G) : F (of k G a • z) = F z := by
    set p := relMap g z
    have hp : p ∈ augIdeal k G := range_relMap_le g ⟨z, rfl⟩
    have hy' : z - s p ∈ relKer (k := k) g := by
      rw [LinearMap.mem_ker, map_sub, hφs, mem_augIdeal.1 hp, map_zero, sub_zero, sub_self]
    have e : of k G a • z - s (relMap g (of k G a • z)) =
        of k G a • (z - s p) + (of k G a • s p - s (of k G a * p)) := by
      rw [relMap_smul, smul_sub]
      abel
    rw [hF_apply, hF_apply, e, map_add, apply_smul_eq hf a hy', relMap_smul, add_assoc, key a p hp]
  have hF_smul (b : MonoidAlgebra k G) (z : ι → MonoidAlgebra k G) :
      F (b • z) = MonoidAlgebra.lift k k G 1 b * F z := by
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add b c hb hc => rw [add_smul, map_add, hb, hc, map_add, add_mul]
    | single h c =>
      rw [← smul_of, smul_assoc, map_smul, hF_of, map_smul, MonoidAlgebra.lift_of, smul_eq_mul,
        smul_eq_mul]
      simp
  have hFy : F y = f y := by
    rw [hF_apply, LinearMap.mem_ker.1 hy, map_zero, sub_zero, map_zero, add_zero]
  rw [← hFy, ← Finset.univ_sum_single y, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hyi : y i ∈ augIdeal k G := by
    simpa using mem_augPowPi.1 (hK hy) i
  have e : Pi.single i (y i) = y i • (Pi.single i 1 : ι → MonoidAlgebra k G) := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [e, hF_smul, mem_augIdeal.1 hyi, zero_mul]

private theorem mem_dualAnnihilator_of_theta_eq_zero (hσ : ∀ h, relMap g (σ h) = of k G h - 1)
    (hσ1 : σ 1 = 0) (hK : relKer (k := k) g ≤ augPowPi k ι 1)
    {f : Module.Dual k ((ι → MonoidAlgebra k G) ⧸ relKerGen (k := k) g)}
    (hθ : theta hσ f = 0) :
    (relKerGen (k := k) g).mkQ.dualMap f ∈ (relKer (k := k) g).dualAnnihilator := by
  obtain ⟨u, hu⟩ := (H2π_eq_zero_iff _).1 hθ
  exact (mem_dualAnnihilator _).2 fun y hy =>
    apply_eq_zero_of_coboundary hσ hσ1 hK (dualMap_mkQ_mem f) u (fun a b => congrFun hu (a, b)) hy

end Cocycle

/-- **Relations and the second cohomology group.** Let $k$ be a field, $G$ a finite group, $I$
the augmentation ideal of the group algebra $k[G]$, the kernel of the $k$-algebra homomorphism
$k[G] \to k$ that sends every element of $G$ to $1$, and $(g_i)_{i \in \iota}$ a family of elements
of $G$, indexed by a finite set $\iota$, that generates $G$. Let $K \subseteq k[G]^\iota$ be the
$k$-submodule of the families $x = (x_i)_{i \in \iota}$ of elements of $k[G]$ with
$\sum_{i \in \iota} x_i \, (g_i - 1) = 0$, and $W$ the $k$-span of the families $hx - x$ with
$h \in G$ and $x \in K$, where $hx = (h x_i)_{i \in \iota}$. Suppose that every entry of every
element of $K$ lies in $I \cdot k[G]$, the $k$-span of the products $ab$ with $a \in I$ and
$b \in k[G]$. Then $\dim_k K \le \dim_k W + \dim_k H^2(G, k)$, where $H^2(G, k)$ is the second
group cohomology of $G$ with coefficients in $k$ on which $G$ acts trivially, and the dimension of
an infinite-dimensional space is taken to be $0$.

Source: proved here. -/
theorem finrank_relKer_le_finrank_relKerGen_add_finrank_H2 {k G : Type u} [Field k] [Group G]
    [Finite G] {ι : Type*} [Fintype ι] (g : ι → G) (hg : Subgroup.closure (Set.range g) = ⊤)
    (hK : relKer (k := k) g ≤ augPowPi k ι 1) :
    Module.finrank k (relKer (k := k) g) ≤
      Module.finrank k (relKerGen (k := k) g) +
        Module.finrank k (groupCohomology.H2 (Rep.trivial k G k)) := by
  classical
  choose σ₀ hσ₀ using fun h : G =>
    augIdeal_le_range_relMap (k := k) g hg (of_sub_one_mem_augIdeal h)
  set σ : G → ι → MonoidAlgebra k G := fun h => if h = 1 then 0 else σ₀ h
  have hσ (h : G) : relMap g (σ h) = of k G h - 1 := by
    by_cases h1 : h = 1
    · simp [σ, h1, MonoidAlgebra.one_def]
    · simp [σ, h1, hσ₀]
  have hσ1 : σ 1 = 0 := by simp [σ]
  have : FiniteDimensional k (MonoidAlgebra k G) :=
    Module.Finite.of_basis (MonoidAlgebra.basis G k)
  have : FiniteDimensional k (H2 (Rep.trivial k G k)) :=
    Module.Finite.of_surjective (H2π (Rep.trivial k G k)).hom
      ((ModuleCat.epi_iff_surjective _).1 inferInstance)
  set Θ := theta hσ
  have h1 : Module.finrank k (Module.Dual k ((ι → MonoidAlgebra k G) ⧸ relKerGen (k := k) g)) +
      Module.finrank k (relKerGen (k := k) g) = Module.finrank k (ι → MonoidAlgebra k G) := by
    rw [Subspace.dual_finrank_eq, Submodule.finrank_quotient_add_finrank]
  have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq (relKer (k := k) g)
  have h3 := LinearMap.finrank_range_add_finrank_ker Θ
  have h4 : Module.finrank k (LinearMap.range Θ) ≤ Module.finrank k (H2 (Rep.trivial k G k)) :=
    Submodule.finrank_le _
  have h5 : Module.finrank k (LinearMap.ker Θ) ≤
      Module.finrank k (relKer (k := k) g).dualAnnihilator := by
    refine LinearMap.finrank_le_finrank_of_injective
      (f := LinearMap.codRestrict (relKer (k := k) g).dualAnnihilator
        ((relKerGen (k := k) g).mkQ.dualMap ∘ₗ (LinearMap.ker Θ).subtype)
        fun z => mem_dualAnnihilator_of_theta_eq_zero hσ hσ1 hK (LinearMap.mem_ker.1 z.2)) ?_
    intro z₁ z₂ hz
    exact Subtype.ext <| LinearMap.dualMap_injective_of_surjective
      (relKerGen (k := k) g).mkQ_surjective (congrArg Subtype.val hz :)
  omega

end MathlibExt.GroupTheory.GolodShafarevich
