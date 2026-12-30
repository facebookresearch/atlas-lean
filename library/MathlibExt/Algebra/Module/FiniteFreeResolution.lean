/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Exact.Basic
/-!
# Modules with a finite free resolution

Let `R` be a ring, not necessarily commutative. A left `R`-module has a finite free resolution of
length `0` if it is zero, and one of length `d + 1` if there is a surjective `R`-linear map to it
from some `Rᵐ` whose kernel has a finite free resolution of length `d`. In a short exact sequence
`0 → M → N → P → 0`, if `M` and either `P` or `N` have finite free resolutions, so does the third
module. A projective module with a finite free resolution is stably free.

Mathlib's `CategoryTheory.ObjectProperty.hasFiniteResolution` describes resolutions by objects
satisfying a given property. In `ModuleCat R`, take that property to be finitely generated and free.
Our unbundled `HasFreeResolution R (d + 1) M` then corresponds to Mathlib's
`hasFiniteResolutionOfLength` at `d`.
-/

@[expose] public section

universe u

open Function

namespace MathlibExt.Algebra

variable (R : Type u) [Ring R]

/-- A left module over a ring $R$ has a finite free resolution of length $0$ if it is zero, and one
of length $d+1$ if, for some natural number $m$, there is a surjective $R$-linear map from $R^m$ to
it whose kernel has a finite free resolution of length $d$. -/
def HasFreeResolution : ℕ → ∀ (M : Type u) [AddCommGroup M] [Module R M], Prop
  | 0, M, _, _ => Subsingleton M
  | d + 1, M, _, _ => ∃ (m : ℕ) (f : (Fin m → R) →ₗ[R] M), Surjective f ∧
      HasFreeResolution d (LinearMap.ker f)

/-- A left module over a ring has a finite free resolution if it has one of length $d$ for some
natural number $d$. -/
def HasFiniteFreeResolution (M : Type u) [AddCommGroup M] [Module R M] : Prop :=
  ∃ d, HasFreeResolution R d M

variable {R}

section Basic

variable {M N P : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P]

/-- Let $M$ and $N$ be isomorphic left modules over a ring. If $M$ has a finite free resolution of
length $d$, then so has $N$. -/
theorem HasFreeResolution.equiv {d : ℕ} (e : M ≃ₗ[R] N) (h : HasFreeResolution R d M) :
    HasFreeResolution R d N := by
  cases d with
  | zero =>
    have : Subsingleton M := h
    exact e.symm.toEquiv.subsingleton
  | succ d =>
    obtain ⟨m, f, hf, hk⟩ := h
    refine ⟨m, e.toLinearMap ∘ₗ f, e.surjective.comp hf, ?_⟩
    rwa [LinearMap.ker_comp_of_ker_eq_bot f e.ker]

/-- Let $M$ and $N$ be isomorphic left modules over a ring. If $M$ has a finite free resolution,
then so has $N$. -/
theorem HasFiniteFreeResolution.equiv (e : M ≃ₗ[R] N) (h : HasFiniteFreeResolution R M) :
    HasFiniteFreeResolution R N := by
  obtain ⟨d, hd⟩ := h
  exact ⟨d, hd.equiv e⟩

private theorem HasFiniteFreeResolution.of_subsingleton [Subsingleton M] : HasFiniteFreeResolution R
    M :=
  ⟨0, ‹_›⟩

/-- Let $M$ be a left module over a ring $R$. If, for some natural number $m$, there is a surjective
$R$-linear map $R^m\to M$ whose kernel has a finite free resolution, then $M$ has a finite free
resolution. -/
theorem HasFiniteFreeResolution.of_surjective {m : ℕ} {f : (Fin m → R) →ₗ[R] M} (hf : Surjective f)
    (h : HasFiniteFreeResolution R (LinearMap.ker f)) : HasFiniteFreeResolution R M := by
  obtain ⟨d, hd⟩ := h
  exact ⟨d + 1, m, f, hf, hd⟩

/-- For every ring $R$ and every natural number $m$, the left $R$-module $R^m$ has a finite free
resolution. -/
theorem HasFiniteFreeResolution.pi (m : ℕ) : HasFiniteFreeResolution R (Fin m → R) := by
  refine .of_surjective (f := LinearMap.id) surjective_id ?_
  have : Subsingleton (LinearMap.ker (LinearMap.id : (Fin m → R) →ₗ[R] _)) := by
    rw [LinearMap.ker_id]
    infer_instance
  exact .of_subsingleton

-- Extensions of modules with resolutions of given lengths.
private theorem HasFreeResolution.extension {a : ℕ} : ∀ {b : ℕ} {M N P : Type u} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] (f : M →ₗ[R] N)
    (g : N →ₗ[R] P), Injective f → Surjective g → LinearMap.range f = LinearMap.ker g →
    HasFreeResolution R a M → HasFreeResolution R b P → HasFiniteFreeResolution R N := by
  induction a with
  | zero =>
    intro b M N P _ _ _ _ _ _ f g hf hg hfg hM hP
    have : Subsingleton M := hM
    have h1 : LinearMap.ker g = ⊥ := by
      rw [← hfg, LinearMap.range_eq_bot]
      exact Subsingleton.elim _ _
    exact ⟨b, hP.equiv (LinearEquiv.ofBijective g ⟨LinearMap.ker_eq_bot.1 h1, hg⟩).symm⟩
  | succ a ih =>
    intro b M N P _ _ _ _ _ _ f g hf hg hfg hM hP
    cases b with
    | zero =>
      have : Subsingleton P := hP
      have h1 : LinearMap.range f = ⊤ := by
        rw [hfg, LinearMap.ker_eq_top]
        exact Subsingleton.elim _ _
      exact ⟨a + 1, hM.equiv (LinearEquiv.ofBijective f ⟨hf, LinearMap.range_eq_top.1 h1⟩)⟩
    | succ b =>
      obtain ⟨m, u, hu, hku⟩ := hM
      obtain ⟨k, v, hv, hkv⟩ := hP
      -- lift the cover of `P` to `N`
      obtain ⟨w, hw⟩ := Module.projective_lifting_property g v hg
      have hgf : ∀ x, g (f x) = 0 := fun x => by
        have h1 : f x ∈ LinearMap.ker g := hfg ▸ LinearMap.mem_range_self f x
        exact h1
      let c₀ : ((Fin m → R) × (Fin k → R)) →ₗ[R] N := (f ∘ₗ u).coprod w
      have hc₀ : Surjective c₀ := by
        intro y
        obtain ⟨z, hz⟩ := hv (g y)
        have h1 : y - w z ∈ LinearMap.range f := by
          rw [hfg, LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply g w, hw, hz, sub_self]
        obtain ⟨x, hx⟩ := h1
        obtain ⟨x', rfl⟩ := hu x
        exact ⟨(x', z), by simp [c₀, hx]⟩
      -- the kernel is an extension of the kernels
      have hgc : ∀ q, g (c₀ q) = v q.2 := fun q => by
        change g (f (u q.1) + w q.2) = _
        rw [map_add, hgf, zero_add, ← LinearMap.comp_apply g w, hw]
      let i : LinearMap.ker u →ₗ[R] LinearMap.ker c₀ :=
        ((LinearMap.inl R _ _) ∘ₗ (LinearMap.ker u).subtype).codRestrict _ fun x => by
          have h1 : u x = 0 := x.2
          simp [c₀, h1]
      let j : LinearMap.ker c₀ →ₗ[R] LinearMap.ker v :=
        ((LinearMap.snd R _ _) ∘ₗ (LinearMap.ker c₀).subtype).codRestrict _ fun q => by
          have h1 : c₀ q = 0 := q.2
          have h2 := hgc q
          rw [h1, map_zero] at h2
          exact h2.symm
      have hi : Injective i := fun x y hxy => by
        have h1 := congrArg (fun q : LinearMap.ker c₀ => (q : (Fin m → R) × (Fin k → R)).1) hxy
        exact Subtype.ext h1
      have hj : Surjective j := by
        rintro ⟨z, hz⟩
        have h1 : w z ∈ LinearMap.range f := by
          rw [hfg, LinearMap.mem_ker, ← LinearMap.comp_apply g w, hw]
          exact hz
        obtain ⟨x, hx⟩ := h1
        obtain ⟨x', rfl⟩ := hu x
        refine ⟨⟨(-x', z), ?_⟩, rfl⟩
        simp [c₀, hx]
      have hij : LinearMap.range i = LinearMap.ker j := by
        ext q
        constructor
        · rintro ⟨x, rfl⟩
          exact Subtype.ext rfl
        · intro hq
          have h1 : (q : (Fin m → R) × (Fin k → R)).2 = 0 := congrArg Subtype.val hq
          have h2 : f (u (q : (Fin m → R) × (Fin k → R)).1) = 0 := by
            have h3 : f (u q.val.1) + w q.val.2 = 0 := q.2
            rwa [h1, map_zero, add_zero] at h3
          refine ⟨⟨(q : (Fin m → R) × (Fin k → R)).1, hf (by rw [h2, map_zero])⟩, ?_⟩
          exact Subtype.ext (Prod.ext rfl h1.symm)
      have hker : HasFiniteFreeResolution R (LinearMap.ker c₀) := ih i j hi hj hij hku hkv
      -- reindex the cover by one finite type
      let e : (Fin (m + k) → R) ≃ₗ[R] (Fin m → R) × (Fin k → R) :=
        (LinearEquiv.funCongrLeft R R finSumFinEquiv).trans
          (LinearEquiv.sumArrowLequivProdArrow (Fin m) (Fin k) R R)
      refine .of_surjective (f := c₀ ∘ₗ e.toLinearMap) (hc₀.comp e.surjective) ?_
      rw [LinearMap.ker_comp]
      exact hker.equiv (e.ofSubmodule' _).symm

/-- **Extensions.** Let $f:M\to N$ and $g:N\to P$ be linear maps of left modules over a ring, $f$
injective and $g$ surjective, such that the range of $f$ is the kernel of $g$. If $M$ and $P$ have
finite free resolutions, then so has $N$. -/
theorem HasFiniteFreeResolution.extension (f : M →ₗ[R] N) (g : N →ₗ[R] P) (hf : Injective f)
    (hg : Surjective g) (hfg : LinearMap.range f = LinearMap.ker g)
    (hM : HasFiniteFreeResolution R M) (hP : HasFiniteFreeResolution R P) :
    HasFiniteFreeResolution R N := by
  obtain ⟨a, ha⟩ := hM
  obtain ⟨b, hb⟩ := hP
  exact ha.extension f g hf hg hfg hb

/-- **Quotients.** Let $f:M\to N$ and $g:N\to P$ be linear maps of left modules over a ring, $f$
injective and $g$ surjective, such that the range of $f$ is the kernel of $g$. If $M$ and $N$ have
finite free resolutions, then so has $P$. -/
theorem HasFiniteFreeResolution.quotient (f : M →ₗ[R] N) (g : N →ₗ[R] P) (hf : Injective f)
    (hg : Surjective g) (hfg : LinearMap.range f = LinearMap.ker g)
    (hM : HasFiniteFreeResolution R M) (hN : HasFiniteFreeResolution R N) :
    HasFiniteFreeResolution R P := by
  obtain ⟨b, hb⟩ := hN
  cases b with
  | zero =>
    have : Subsingleton N := hb
    have : Subsingleton P := hg.subsingleton
    exact .of_subsingleton
  | succ b =>
    obtain ⟨m, u, hu, hku⟩ := hb
    refine .of_surjective (f := g ∘ₗ u) (hg.comp hu) ?_
    -- the kernel is an extension of `M` by the kernel of `u`
    let i : LinearMap.ker u →ₗ[R] LinearMap.ker (g ∘ₗ u) :=
      (LinearMap.ker u).subtype.codRestrict _ fun x => by
        have h1 : u x = 0 := x.2
        simp [h1]
    let e : M ≃ₗ[R] LinearMap.range f := LinearEquiv.ofInjective f hf
    let j₀ : LinearMap.ker (g ∘ₗ u) →ₗ[R] LinearMap.range f :=
      (u ∘ₗ (LinearMap.ker (g ∘ₗ u)).subtype).codRestrict _ fun x => by
        rw [hfg]
        exact x.2
    have hj : Surjective j₀ := by
      rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := hu y
      refine ⟨⟨x, ?_⟩, rfl⟩
      rw [hfg] at hy
      exact hy
    refine HasFiniteFreeResolution.extension i j₀ (fun x y h => Subtype.ext (congrArg
      (fun q : LinearMap.ker (g ∘ₗ u) => (q : Fin m → R)) h)) hj ?_ ⟨b, hku⟩ (hM.equiv e)
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact Subtype.ext y.2
    · intro hx
      exact ⟨⟨x, congrArg Subtype.val hx⟩, rfl⟩

/-- Let $M$ be a projective left module over a ring $R$. If $M$ has a finite free resolution of
length $d$, then there are natural numbers $m$ and $k$ with $M\oplus R^k\cong R^m$. -/
theorem HasFreeResolution.exists_prod_equiv {d : ℕ} : ∀ {M : Type u} [AddCommGroup M] [Module R M],
    Module.Projective R M → HasFreeResolution R d M →
      ∃ m k : ℕ, Nonempty ((M × (Fin k → R)) ≃ₗ[R] (Fin m → R)) := by
  induction d with
  | zero =>
    intro M _ _ _ hM
    have : Subsingleton M := hM
    exact ⟨0, 0, ⟨LinearEquiv.ofSubsingleton _ _⟩⟩
  | succ d ih =>
    intro M _ _ hproj hM
    obtain ⟨m, f, hf, hk⟩ := hM
    obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
    -- the kernel is a complement of a copy of `M`
    let e : (M × LinearMap.ker f) ≃ₗ[R] (Fin m → R) :=
      (LinearEquiv.prodComm R _ _).trans
        ((LinearMap.exact_subtype_ker_map f).splitSurjectiveEquiv
          (LinearMap.ker f).injective_subtype ⟨s, hs⟩).val.symm
    have hproj' : Module.Projective R (LinearMap.ker f) :=
      Module.Projective.of_split (e.toLinearMap ∘ₗ LinearMap.inr R M (LinearMap.ker f))
        (LinearMap.snd R M (LinearMap.ker f) ∘ₗ e.symm.toLinearMap) (by ext x; simp)
    obtain ⟨a, b, ⟨g⟩⟩ := ih hproj' hk
    refine ⟨m + b, a, ⟨?_⟩⟩
    let e₂ : ((Fin m → R) × (Fin b → R)) ≃ₗ[R] (Fin (m + b) → R) :=
      ((LinearEquiv.funCongrLeft R R finSumFinEquiv).trans
        (LinearEquiv.sumArrowLequivProdArrow (Fin m) (Fin b) R R)).symm
    exact (((LinearEquiv.refl R M).prodCongr g.symm).trans
      (LinearEquiv.prodAssoc R M _ _).symm).trans ((e.prodCongr (LinearEquiv.refl R _)).trans e₂)

/-- A projective left module with a finite free resolution over a ring is stably free. -/
theorem HasFiniteFreeResolution.isStablyFree [Module.Projective R M]
    (h : HasFiniteFreeResolution R M) : Module.IsStablyFree R M := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨m, k, ⟨e⟩⟩ := hd.exists_prod_equiv inferInstance
  have : Module.Free R (M × (Fin k → R)) := .of_equiv e.symm
  exact .of_free_prod R M (Fin k → R)

end Basic

end MathlibExt.Algebra
