/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Algebra.Module.LocalizedModule.Away

/-!
# Sheaves on an affine scheme determined by a quasi-compact open subset

Let `H` be a sheaf of modules on `Spec R` whose sections are determined by, and extend from, their
restrictions to a quasi-compact open subset. If the sections of `H` over the members of a finite
cover of this subset by basic open subsets localize, then so do the global sections of `H`.

The plan of `LocalOn`, `isLocalizing_of_extends`, `localOn_of_restrict` and `res_of_isLocalizing`
parallels the private declarations `Aux`, `Aux.of_eq_iSup_basicOpen`,
`aux_basicOpen_of_aux_restrict` and `isLocalizing_iff_aux` of Mathlib's
`Mathlib/AlgebraicGeometry/Modules/Tilde.lean`; the code here is separate.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite PrimeSpectrum

namespace AlgebraicGeometry.PushforwardLocalizing

variable {R : CommRingCat.{u}} (H : (Spec R).Modules)

/-- The restriction map between the sections of a sheaf of modules on `Spec R` over two open
subsets, as an additive map. -/
def res {V W : (Spec R).Opens} (h : V ≤ W) : Γ(H, W) →+ Γ(H, V) :=
  (H.presheaf.map (homOfLE h).op).hom

variable {H}

/-- Restricting a section to `V` and then to `U` is restricting it to `U`. -/
@[simp] lemma res_res {U V W : (Spec R).Opens} (h : U ≤ V) (h' : V ≤ W) (s : Γ(H, W)) :
    res H h (res H h' s) = res H (h.trans h') s := by
  simp only [res]
  rw [← AddMonoidHom.comp_apply, ← AddCommGrpCat.hom_comp, ← Functor.map_comp]
  rfl

/-- The restriction of a section to the open subset on which it is defined is this section. -/
@[simp] lemma res_self {V : (Spec R).Opens} (h : V ≤ V) (s : Γ(H, V)) : res H h s = s := by
  have : homOfLE h = 𝟙 V := rfl
  simp only [res, this, op_id, CategoryTheory.Functor.map_id]
  rfl

/-- The restriction of sections commutes with the multiplication by elements of `R`. This is a
corollary of `AlgebraicGeometry.Scheme.Modules.map_smul_Spec`. -/
@[simp] lemma res_smul {V W : (Spec R).Opens} (h : V ≤ W) (r : R) (s : Γ(H, W)) :
    res H h (r • s) = r • res H h s :=
  H.map_smul_Spec (homOfLE h).op r s

/-- Sections agreeing on a cover are equal. -/
private lemma ext_of_cover {ι : Type*} (U : ι → (Spec R).Opens) {V : (Spec R).Opens}
    (hU : ∀ i, U i ≤ V) (hV : V ≤ ⨆ i, U i) {s t : Γ(H, V)}
    (h : ∀ i, res H (hU i) s = res H (hU i) t) : s = t :=
  TopCat.Sheaf.eq_of_locally_eq' ⟨_, H.isSheaf⟩ U V (fun i => homOfLE (hU i)) hV s t h

/-- Sections glue. -/
private lemma exists_glue {ι : Type*} (U : ι → (Spec R).Opens) {V : (Spec R).Opens}
    (hU : ∀ i, U i ≤ V) (hV : V ≤ ⨆ i, U i) (s : ∀ i, Γ(H, U i))
    (h : ∀ i j, res H (inf_le_left : U i ⊓ U j ≤ U i) (s i) = res H inf_le_right (s j)) :
    ∃ t : Γ(H, V), ∀ i, res H (hU i) t = s i := by
  obtain ⟨t, ht, -⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨_, H.isSheaf⟩ U V
    (fun i => homOfLE (hU i)) hV s h
  exact ⟨t, ht⟩

/-- The basic open subset `D(g)` of `Spec R`, as an open subset of the scheme. -/
abbrev D (g : R) : (Spec R).Opens := PrimeSpectrum.basicOpen g

private lemma D_mul (f g : R) : D (f * g) = D f ⊓ D g := PrimeSpectrum.basicOpen_mul f g

/-- On an open subset of `D(f)`, two sections with the same product with a power of `f` are equal.
This is a corollary of `AlgebraicGeometry.Scheme.Modules.isSMulRegular_of_le_basicOpen` and
`IsSMulRegular.pow`. -/
lemma regular {V : (Spec R).Opens} {f : R} (h : V ≤ D f) (n : ℕ) {s t : Γ(H, V)}
    (e : f ^ n • s = f ^ n • t) : s = t :=
  ((H.isSMulRegular_of_le_basicOpen h).pow n) e

private lemma divisible {V : (Spec R).Opens} {f : R} (h : V ≤ D f) (n : ℕ) (s : Γ(H, V)) :
    ∃ t : Γ(H, V), f ^ n • t = s := by
  have h1 : IsUnit (algebraMap R (Module.End R Γ(H, V)) (f ^ n)) := by
    rw [map_pow]; exact (H.isUnit_algebraMap_end_of_le_basicOpen f h).pow n
  exact ((Module.End.isUnit_iff _).mp h1).surjective s

/-- The sheaf `H` localizes on `D(g)`: for every basic open subset `D(f)` contained in `D(g)`, each
section over `D(g)` vanishing on `D(f)` is killed by a power of `f`, and each section over `D(f)`
extends to `D(g)` after multiplication by a power of `f`. -/
def LocalOn (H : (Spec R).Modules) (g : R) : Prop :=
  ∀ f : R, ∀ h : D f ≤ D g,
    (∀ s : Γ(H, D g), res H h s = 0 → ∃ n : ℕ, f ^ n • s = 0) ∧
    ∀ s : Γ(H, D f), ∃ (n : ℕ) (t : Γ(H, D g)), res H h t = f ^ n • s

/-- Sections over `D(k) ⊆ D(g)` vanishing on `D(f) ∩ D(k)` are killed by a power of `f`. -/
private lemma LocalOn.kill {g : R} (hg : LocalOn H g) (k f : R) (hk : D k ≤ D g) (d : Γ(H, D k))
    (hd : res H (D_mul f k ▸ inf_le_right : D (f * k) ≤ D k) d = 0) : ∃ m : ℕ, f ^ m • d = 0 := by
  have hfk : D (f * k) ≤ D k := D_mul f k ▸ inf_le_right
  obtain ⟨n, t, ht⟩ := (hg k hk).2 d
  obtain ⟨m, hm⟩ := (hg (f * k) (hfk.trans hk)).1 t (by
    rw [← res_res hfk hk, ht, res_smul, hd, smul_zero])
  refine ⟨m, regular (f := k) le_rfl (m + n) ?_⟩
  have h1 := congrArg (res H hk) hm
  rw [res_smul, ht, map_zero, mul_pow, smul_smul] at h1
  rw [smul_zero, smul_smul, ← h1]
  congr 1; ring

/-- Extension of sections from `D(f) ∩ D(g)` to `D(g)`, up to a power of `f`. -/
private lemma LocalOn.extend {g : R} (hg : LocalOn H g) (f : R) (s : Γ(H, D f)) :
    ∃ (n : ℕ) (t : Γ(H, D g)), res H (D_mul f g ▸ inf_le_right : D (f * g) ≤ D g) t =
      f ^ n • res H (D_mul f g ▸ inf_le_left : D (f * g) ≤ D f) s := by
  have h1 : D (f * g) ≤ D g := D_mul f g ▸ inf_le_right
  have h2 : D (f * g) ≤ D f := D_mul f g ▸ inf_le_left
  obtain ⟨n, t, ht⟩ := (hg (f * g) h1).2 (res H h2 s)
  obtain ⟨t', rfl⟩ := divisible (f := g) le_rfl n t
  refine ⟨n, t', regular (f := g) h1 n ?_⟩
  rw [← res_smul, ht, mul_pow, smul_smul]
  congr 1
  exact mul_comm _ _

/-- **Localization from a quasi-compact open subset.** Let `H` be a sheaf of modules on `Spec R` and
let `W` be the union of finitely many basic open subsets on which `H` localizes. Suppose that a
section of `H` over an open subset `V` is zero as soon as it vanishes on the intersection of `V` and
`W`, and that every section over `W` extends to a global section. Then, for every `f` in `R`, the
restriction from the global sections of `H` to its sections over `D(f)` is the localization away
from `f`. -/
theorem isLocalizing_of_extends {ι : Type*} [Finite ι] (g : ι → R) (W : (Spec R).Opens)
    (hW : W = ⨆ i, D (g i)) (hloc : ∀ i, LocalOn H (g i))
    (hinj : ∀ V : (Spec R).Opens, ∀ s : Γ(H, V), res H (inf_le_left : V ⊓ W ≤ V) s = 0 → s = 0)
    (hsurj : ∀ s : Γ(H, W), ∃ t : Γ(H, ⊤), res H le_top t = s) :
    IsLocalizing (modulesSpecToSheaf.obj H) := by
  have hg (i : ι) : D (g i) ≤ W := hW ▸ le_iSup_of_le i le_rfl
  have ext0 (V : (Spec R).Opens) (s : Γ(H, V))
      (h : ∀ i, res H (inf_le_left : V ⊓ D (g i) ≤ V) s = 0) : s = 0 := by
    refine hinj V s (ext_of_cover (fun i => V ⊓ D (g i)) (fun i => inf_le_inf_left V (hg i)) ?_
      fun i => ?_)
    · rw [hW]; exact (inf_iSup_eq V fun i => D (g i)).le
    · rw [res_res, h, map_zero]
  have bound (n : ι → ℕ) : ∃ N, ∀ i, n i ≤ N :=
    ⟨⨆ i, n i, fun i => le_ciSup (Set.finite_range n |>.bddAbove) i⟩
  intro f
  have surj (s : Γ(H, D f)) : ∃ (n : ℕ) (T : Γ(H, ⊤)), f ^ n • s = res H le_top T := by
    choose n t ht using fun i => (hloc i).extend f s
    obtain ⟨N, hN⟩ := bound n
    let t' (i : ι) : Γ(H, D (g i)) := f ^ (N - n i) • t i
    have ht' (i : ι) (h : D (f * g i) ≤ D (g i)) (h' : D (f * g i) ≤ D f) :
        res H h (t' i) = f ^ N • res H h' s := by
      rw [res_smul, ht, smul_smul, ← pow_add, Nat.sub_add_cancel (hN i)]
    have hkill (i j : ι) : ∃ m : ℕ, f ^ m •
        (res H (D_mul (g i) (g j) ▸ inf_le_left : D (g i * g j) ≤ D (g i)) (t' i) -
          res H (D_mul (g i) (g j) ▸ inf_le_right : D (g i * g j) ≤ D (g j)) (t' j)) = 0 := by
      refine (hloc i).kill (g i * g j) f (D_mul (g i) (g j) ▸ inf_le_left) _ ?_
      have h1 : D (f * (g i * g j)) ≤ D (f * g i) := by
        rw [D_mul, D_mul, D_mul]; exact inf_le_inf_left _ inf_le_left
      have h2 : D (f * (g i * g j)) ≤ D (f * g j) := by
        rw [D_mul, D_mul, D_mul]; exact inf_le_inf_left _ inf_le_right
      have hi : D (f * g i) ≤ D (g i) := D_mul f (g i) ▸ inf_le_right
      have hj : D (f * g j) ≤ D (g j) := D_mul f (g j) ▸ inf_le_right
      have hi' : D (f * g i) ≤ D f := D_mul f (g i) ▸ inf_le_left
      have hj' : D (f * g j) ≤ D f := D_mul f (g j) ▸ inf_le_left
      rw [map_sub, res_res, res_res, ← res_res h1 hi, ← res_res h2 hj, ht' i hi hi', ht' j hj hj',
        res_smul, res_smul, res_res, res_res, sub_self]
    choose m hm using hkill
    obtain ⟨K, hK⟩ := bound fun i => ⨆ j, m i j
    have hK' (i j : ι) : m i j ≤ K :=
      (le_ciSup (Set.finite_range (m i)).bddAbove j).trans (hK i)
    obtain ⟨w, hw⟩ := exists_glue (H := H) (fun i => D (g i)) hg hW.le (fun i => f ^ K • t' i) (by
      intro i j
      have hij : D (g i) ⊓ D (g j) = D (g i * g j) := (D_mul _ _).symm
      have h1 : D (g i * g j) ≤ D (g i) := hij ▸ inf_le_left
      have h2 : D (g i * g j) ≤ D (g j) := hij ▸ inf_le_right
      have e : f ^ K • res H h1 (t' i) = f ^ K • res H h2 (t' j) := by
        rw [← sub_eq_zero, ← smul_sub, ← Nat.sub_add_cancel (hK' i j), pow_add, mul_smul, hm,
          smul_zero]
      have := congrArg (res H hij.le) e
      simpa using this)
    obtain ⟨T, hT⟩ := hsurj w
    refine ⟨K + N, T, ?_⟩
    rw [← sub_eq_zero]
    refine ext0 _ _ fun i => ?_
    have h1 : D f ⊓ D (g i) = D (f * g i) := (D_mul _ _).symm
    have hi : D (f * g i) ≤ D (g i) := h1 ▸ inf_le_right
    have hi' : D (f * g i) ≤ D f := h1 ▸ inf_le_left
    have e : res H hi' (f ^ (K + N) • s - res H le_top T) = 0 := by
      rw [map_sub, res_res, ← res_res (hi.trans (hg i)) le_top, hT, ← res_res hi (hg i), hw,
        res_smul, res_smul, ht' i hi hi', smul_smul, ← pow_add, sub_self]
    have := congrArg (res H h1.le) e
    simpa using this
  have inj (t : Γ(H, ⊤)) (ht : res H (le_top : D f ≤ ⊤) t = 0) : ∃ n : ℕ, f ^ n • t = 0 := by
    have h (i : ι) : ∃ n : ℕ, f ^ n • res H (le_top : D (g i) ≤ ⊤) t = 0 := by
      refine (hloc i).kill (g i) f le_rfl _ ?_
      have h2 : D (f * g i) ≤ D f := D_mul f (g i) ▸ inf_le_left
      rw [res_res, ← res_res h2 le_top, ht, map_zero]
    choose n hn using h
    obtain ⟨N, hN⟩ := bound n
    refine ⟨N, ext0 ⊤ _ fun i => ?_⟩
    have e : res H (le_top : D (g i) ≤ ⊤) (f ^ N • t) = 0 := by
      rw [res_smul, ← Nat.sub_add_cancel (hN i), pow_add, mul_smul, hn, smul_zero]
    have := congrArg (res H (inf_le_right : ⊤ ⊓ D (g i) ≤ D (g i))) e
    simpa using this
  refine IsLocalizedModule.Away.mk_of_addCommGroup ?_ (fun s => surj s) (fun t ht => inj t ht)
  exact H.isUnit_algebraMap_end_of_le_basicOpen f le_rfl

section Chart

variable {S : CommRingCat.{u}} (a : R ⟶ S) [IsOpenImmersion (Spec.map a)]

/-- The sections over `V` of the restriction of `H` along an open immersion `Spec S ⟶ Spec R`, as
sections of `H` over the image of `V`. -/
def up (H : (Spec R).Modules) (V : (Spec S).Opens) :
    Γ(H.restrict (Spec.map a), V) →+ Γ(H, Spec.map a ''ᵁ V) :=
  (H.restrictAppIso (Spec.map a) V).hom.hom

/-- The sections of `H` over the image of `V` under an open immersion `Spec S ⟶ Spec R`, as sections
over `V` of the restriction of `H`. -/
def down (H : (Spec R).Modules) (V : (Spec S).Opens) :
    Γ(H, Spec.map a ''ᵁ V) →+ Γ(H.restrict (Spec.map a), V) :=
  (H.restrictAppIso (Spec.map a) V).inv.hom

/-- Let `a : R ⟶ S` give an open immersion `Spec S ⟶ Spec R`. The map `up` sends the image of a
section under `down` to this section. -/
lemma up_down (V : (Spec S).Opens) (x : Γ(H, Spec.map a ''ᵁ V)) : up a H V (down a H V x) = x := rfl

private lemma up_injective (V : (Spec S).Opens) : Function.Injective (up a H V) := fun _ _ h => h

/-- Let `a : R ⟶ S` give an open immersion `Spec S ⟶ Spec R`. The map `up` carries the
multiplication by the image in `S` of an element of `R` to the multiplication by this element. This
is a corollary of `AlgebraicGeometry.Scheme.Modules.restrictAppIso_smul_Spec`. -/
lemma up_smul (V : (Spec S).Opens) (r : R) (x : Γ(H.restrict (Spec.map a), V)) :
    up a H V (a r • x) = r • up a H V x :=
  Scheme.Modules.restrictAppIso_smul_Spec a r x

private lemma up_res {V V' : (Spec S).Opens} (h : V' ≤ V) (x : Γ(H.restrict (Spec.map a), V)) :
    up a H V' (res (H.restrict (Spec.map a)) h x) =
      res H (Scheme.Hom.image_mono (Spec.map a) h) (up a H V x) := rfl

variable (H) in
/-- If the global sections of a sheaf of modules `H` on `Spec R` localize to its sections over the
basic open subsets, then, for every `f` in `R`, each global section vanishing on `D(f)` is killed by
a power of `f`, and each section over `D(f)` extends to a global section after multiplication by a
power of `f`. -/
lemma res_of_isLocalizing : IsLocalizing (modulesSpecToSheaf.obj H) →
    ∀ f : R, (∀ s : Γ(H, ⊤), res H (le_top : D f ≤ ⊤) s = 0 → ∃ n : ℕ, f ^ n • s = 0) ∧
      ∀ s : Γ(H, D f), ∃ (n : ℕ) (t : Γ(H, ⊤)), res H (le_top : D f ≤ ⊤) t = f ^ n • s := by
  intro h f
  have hloc : IsLocalizedModule.Away f
      ((modulesSpecToSheaf.obj H).obj.map (PrimeSpectrum.basicOpen f).leTop.op).hom := h f
  refine ⟨fun s hs => ?_, fun s => ?_⟩
  · obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalizedModule.eq_zero_iff (.powers f)
      ((modulesSpecToSheaf.obj H).obj.map (PrimeSpectrum.basicOpen f).leTop.op).hom).mp hs
    exact ⟨n, hn⟩
  · obtain ⟨n, t, ht⟩ := hloc.surj _ _ s
    exact ⟨n, t, ht.symm⟩

/-- Let `a : R ⟶ S` be a homomorphism of commutative rings inducing an open immersion of spectra
with image `D(g)`. If the global sections of the restriction of `H` to `Spec S` localize to its
sections over the basic open subsets, then `H` localizes on `D(g)`. -/
theorem localOn_of_restrict (g : R) (hg : (Spec.map a).opensRange = D g)
    (h : IsLocalizing (modulesSpecToSheaf.obj (H.restrict (Spec.map a)))) : LocalOn H g := by
  have htop : Spec.map a ''ᵁ ⊤ = D g := by rw [Scheme.Hom.image_top_eq_opensRange, hg]
  intro f hf
  have hf' : Spec.map a ''ᵁ (D (a f)) = D f := by
    have h1 : D (a f) = Spec.map a ⁻¹ᵁ (D f) := (SpecMap_preimage_basicOpen a f).symm
    rw [h1, Scheme.Hom.image_preimage_eq_opensRange_inf, hg]
    exact inf_eq_right.mpr hf
  obtain ⟨h1, h2⟩ := res_of_isLocalizing _ h (a f)
  refine ⟨fun t ht => ?_, fun s => ?_⟩
  · obtain ⟨n, hn⟩ := h1 (down a H ⊤ (res H htop.le t)) (by
      apply up_injective
      rw [up_res, up_down, map_zero, res_res, ← res_res hf'.le hf, ht, map_zero])
    have h3 := congrArg (up a H ⊤) hn
    rw [← map_pow, up_smul, up_down, map_zero] at h3
    have h4 := congrArg (res H htop.ge) h3
    rw [res_smul, res_res, res_self, map_zero] at h4
    exact ⟨n, h4⟩
  · obtain ⟨n, t, ht⟩ := h2 (down a H _ (res H hf'.le s))
    have h3 := congrArg (up a H _) ht
    rw [up_res, ← map_pow, up_smul, up_down] at h3
    have h4 := congrArg (res H hf'.ge) h3
    rw [res_smul, res_res, res_res, res_self] at h4
    exact ⟨n, res H htop.ge (up a H ⊤ t), by rw [res_res]; exact h4⟩

end Chart

end AlgebraicGeometry.PushforwardLocalizing
