/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.LinearAlgebra.Prod

/-!
# The contractible three-term complex of a pair of modules

The complex `N→M×N→M` has inclusion into the second component and
projection onto the first component. Projection onto the second component
and inclusion into the first component give a chain contraction. Every
additive coefficient functor transports this contraction, without a
flatness hypothesis.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uD vD

namespace ChainComplex

open CategoryTheory Limits HomologicalComplex

variable (R : Type uR) [CommRing R] (M N : ModuleCat.{uM} R)

/-- The disk-pair modules occupy degrees zero, one and two.

\(K_0=M,\quad K_1=M\times N,\quad K_2=N\).

Source: derived here. -/
def diskPairObjects : ℕ → ModuleCat.{uM} R
  | 0 => M
  | 1 => ModuleCat.of R (M × N)
  | 2 => N
  | _ + 3 => ModuleCat.of R (Fin 0 → M)

/-- The differential is projection followed by the second inclusion in the preceding degree.

\(d_1=\operatorname{fst},\quad d_2=\operatorname{inr},\quad d_n=0\;(n\ge3)\).

Source: derived here. -/
def diskPairDifferential : ∀ n, diskPairObjects R M N (n + 1) ⟶ diskPairObjects R M N n
  | 0 => ModuleCat.ofHom (LinearMap.fst R M N)
  | 1 => ModuleCat.ofHom (LinearMap.inr R M N)
  | _ + 2 => 0

private theorem diskPairDifferential_sq (n : ℕ) :
    diskPairDifferential R M N (n + 1) ≫ diskPairDifferential R M N n = 0 := by
  cases n with
  | zero =>
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  | succ n =>
    cases n <;> simp only [diskPairDifferential, zero_comp]

/-- The three-term disk pair is a chain complex with the displayed differential.

\(K=(N\xrightarrow{\operatorname{inr}}M\times N\xrightarrow{\operatorname{fst}}M)\).

Source: derived here. -/
def diskPair : ChainComplex (ModuleCat.{uM} R) ℕ :=
  ChainComplex.of (diskPairObjects R M N) (diskPairDifferential R M N)
    (by exact diskPairDifferential_sq R M N)

/-- The contracting components are the complementary inclusion and projection.

\(h_{0,1}=\operatorname{inl},\quad h_{1,2}=\operatorname{snd}\).

Source: derived here. -/
def diskPairContractingComponents :
    ∀ i j, (ComplexShape.down ℕ).Rel j i → (diskPair R M N).X i ⟶ (diskPair R M N).X j
  | 0, 1, _ => ModuleCat.ofHom (LinearMap.inl R M N)
  | 1, 2, _ => ModuleCat.ofHom (LinearMap.snd R M N)
  | _, _, _ => 0

/-- The null-homotopic map obtained from these components is the identity of the disk pair.

\(dh+hd=\mathrm{id}_K\).

Source: derived here. -/
theorem diskPair_nullHomotopicMap_eq_id :
    Homotopy.nullHomotopicMap' (diskPairContractingComponents R M N) =
      𝟙 (diskPair R M N) := by
  ext i : 1
  rcases i with _ | (_ | (_ | n))
  · rw [Homotopy.nullHomotopicMap'_f_of_not_rel_left
      (show (ComplexShape.down ℕ).Rel 1 0 from rfl)
      (by intro l hl; exact Nat.succ_ne_zero l hl) (diskPairContractingComponents R M N)]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    rfl
  · rw [Homotopy.nullHomotopicMap'_f
      (show (ComplexShape.down ℕ).Rel 2 1 from rfl)
      (show (ComplexShape.down ℕ).Rel 1 0 from rfl) (diskPairContractingComponents R M N)]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (x.1, 0) + (0, x.2) = x
    exact Prod.ext (add_zero x.1) (zero_add x.2)
  · rw [Homotopy.nullHomotopicMap'_f
      (show (ComplexShape.down ℕ).Rel 3 2 from rfl)
      (show (ComplexShape.down ℕ).Rel 2 1 from rfl) (diskPairContractingComponents R M N)]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change x + 0 = x
    exact add_zero x
  · rw [Homotopy.nullHomotopicMap'_f
      (show (ComplexShape.down ℕ).Rel (n + 4) (n + 3) from rfl)
      (show (ComplexShape.down ℕ).Rel (n + 3) (n + 2) from rfl)
      (diskPairContractingComponents R M N)]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (0 : Fin 0 → M) = x
    funext j
    exact Fin.elim0 j

/-- The disk pair has an explicit chain homotopy from its identity to zero.

\(\mathrm{id}_K\simeq0\).

Source: derived here. -/
def diskPairContraction : Homotopy (𝟙 (diskPair R M N)) 0 :=
  (Homotopy.ofEq (diskPair_nullHomotopicMap_eq_id R M N).symm).trans
    (Homotopy.nullHomotopy' (diskPairContractingComponents R M N))

/-- Every degree of homology of the disk pair has zero identity map.

\(\mathrm{id}_{H_i(K)}=0\).

Source: derived here. -/
theorem diskPair_homology_identity_eq_zero (i : ℕ) :
    𝟙 ((diskPair R M N).homology i) = 0 := by
  have h := (diskPairContraction R M N).homologyMap_eq i
  simpa only [HomologicalComplex.homologyMap_id, HomologicalComplex.homologyMap_zero] using h

section Naturality

variable {M N} {M' N' : ModuleCat.{uM} R}

/-- A pair of module maps acts on the three disk-pair components.

\((a,b)_0=a,\quad(a,b)_1=a\times b,\quad(a,b)_2=b\).

Source: derived here. -/
def diskPairMapComponents (a : M ⟶ M') (b : N ⟶ N') :
    ∀ i, (diskPair R M N).X i ⟶ (diskPair R M' N').X i
  | 0 => a
  | 1 => ModuleCat.ofHom (a.hom.prodMap b.hom)
  | 2 => b
  | _ + 3 => 0

private theorem diskPairMapComponents_comm (a : M ⟶ M') (b : N ⟶ N') (i : ℕ) :
    diskPairMapComponents R a b (i + 1) ≫ (diskPair R M' N').d (i + 1) i =
      (diskPair R M N).d (i + 1) i ≫ diskPairMapComponents R a b i := by
  rcases i with _ | (_ | n)
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (0, b x) = (a 0, b x)
    rw [map_zero]
  · simp only [diskPair, ChainComplex.of_d, diskPairDifferential, zero_comp, comp_zero]

/-- Every pair of module maps induces a chain map of disk pairs.

\(K(a,b):K(M,N)\to K(M',N')\).

Source: derived here. -/
def diskPairMap (a : M ⟶ M') (b : N ⟶ N') : diskPair R M N ⟶ diskPair R M' N' :=
  ChainComplex.ofHom (diskPairMapComponents R a b)
    (by exact diskPairMapComponents_comm R a b)

/-- The identity pair induces the identity chain map.

\(K(1,1)=1_K\).

Source: derived here. -/
theorem diskPairMap_id : diskPairMap R (𝟙 M) (𝟙 N) = 𝟙 (diskPair R M N) := by
  ext i : 1
  rcases i with _ | (_ | (_ | n))
  · rfl
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  · rfl
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext j
    exact Fin.elim0 j

/-- Disk-pair maps preserve the order of pairwise module-map composition.

\(K(a'a,b'b)=K(a',b')K(a,b)\).

Source: derived here. -/
theorem diskPairMap_comp {M'' N'' : ModuleCat.{uM} R}
    (a : M ⟶ M') (b : N ⟶ N') (a' : M' ⟶ M'') (b' : N' ⟶ N'') :
    diskPairMap R (a ≫ a') (b ≫ b') = diskPairMap R a b ≫ diskPairMap R a' b' := by
  ext i : 1
  rcases i with _ | (_ | (_ | n))
  · rfl
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  · rfl
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext j
    exact Fin.elim0 j

end Naturality

section Coefficients

variable {D : Type uD} [Category.{vD} D] [Preadditive D]
  (F : ModuleCat.{uM} R ⥤ D) [F.Additive]

/-- Every additive coefficient functor transports the explicit disk-pair contraction.

\(\mathrm{id}_{F(K)}\simeq0\).

Source: derived here. -/
def diskPairMappedContraction :
    Homotopy (𝟙 ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj (diskPair R M N))) 0 := by
  simpa only [Functor.map_id, Functor.map_zero] using F.mapHomotopy (diskPairContraction R M N)

/-- Whenever homology is defined, the additive coefficient image remains acyclic.

\(\mathrm{id}_{H_i(F(K))}=0\).

Source: derived here. -/
theorem diskPairMapped_homology_identity_eq_zero (i : ℕ)
    [((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj (diskPair R M N)).HasHomology i] :
    𝟙 (((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj (diskPair R M N)).homology i) = 0 := by
  have h := (diskPairMappedContraction R M N F).homologyMap_eq i
  simpa only [HomologicalComplex.homologyMap_id, HomologicalComplex.homologyMap_zero] using h

end Coefficients

end ChainComplex
