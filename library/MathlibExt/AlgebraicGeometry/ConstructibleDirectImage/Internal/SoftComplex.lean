/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ConstructibleDirectImage.Internal.StalkSystem
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Soft complexes through their compactly supported sections

A `SoftComplex k E` is a complex of vector spaces whose elements have compact supports in `E`
which can be cut along open sets. The compactly supported sections of a complex of flasque
sheaves on a locally compact Hausdorff space are the example. Its direct image with proper
supports under a continuous map (`SoftComplex.map`) keeps the sections and replaces the supports
by their images. The condition `SoftComplex.LocConst Γ S e` says that the stalk cohomology of `Γ`
is finite dimensional and constant along the subset `S` near `e`.

The Mayer–Vietoris statements concern the cohomology with compact supports of the slices of two
closed relations (`SoftComplex.isLocSys_union`), and the direct images of the sections supported
in two open sets (`SoftComplex.locConst_map_restrict_union`).
-/

@[expose] public section

open Filter Topology Set

namespace MathlibExt.AlgebraicGeometry.ConstructibleDirectImage.Internal

/-- A complex of vector spaces with compact supports in `E` which can be cut along open sets. -/
structure SoftComplex (k : Type) [Field k] (E : Type) [TopologicalSpace E] where
  /-- The sections in each degree. -/
  X : ℤ → Type
  /-- The sections in each degree form an abelian group. -/
  [addCommGroup : ∀ j, AddCommGroup (X j)]
  /-- The sections in each degree form a vector space over `k`. -/
  [module : ∀ j, Module k (X j)]
  /-- The differentials; only those between consecutive degrees are used. -/
  d : ∀ i j, X i →ₗ[k] X j
  /-- The composite of two differentials is zero. -/
  d_comp_d : ∀ i j l (s : X i), d j l (d i j s) = 0
  /-- The support of a section. -/
  supp : ∀ {j}, X j → Set E
  /-- Supports are compact. -/
  isCompact_supp : ∀ {j} (s : X j), IsCompact (supp s)
  /-- The zero section has empty support. -/
  supp_zero : ∀ j, supp (0 : X j) = ∅
  /-- The support of a sum is contained in the union of the supports. -/
  supp_add : ∀ {j} (s t : X j), supp (s + t) ⊆ supp s ∪ supp t
  /-- Multiplication by a scalar does not enlarge the support. -/
  supp_smul : ∀ {j} (c : k) (s : X j), supp (c • s) ⊆ supp s
  /-- The differentials do not enlarge the support. -/
  supp_d : ∀ i j (s : X i), supp (d i j s) ⊆ supp s
  /-- A section can be cut: if its support does not meet `P ∩ Q`, some section agrees with it
  on `P` and vanishes on `Q`. -/
  cut : ∀ {j} (s : X j) (P Q : Set E), IsOpen P → IsOpen Q → Disjoint (supp s ∩ P) Q →
    ∃ v : X j, supp v ⊆ supp s ∧ Disjoint (supp (s - v)) P ∧ Disjoint (supp v) Q

attribute [instance] SoftComplex.addCommGroup SoftComplex.module

namespace SoftComplex

variable {k : Type} [Field k] {E : Type} [TopologicalSpace E] (Γ : SoftComplex k E)

/-- The sections whose support does not meet a set. -/
def van (j : ℤ) (C : Set E) : Submodule k (Γ.X j) where
  carrier := {s | Disjoint (Γ.supp s) C}
  zero_mem' := by simp [Γ.supp_zero]
  add_mem' {s t} hs ht :=
    (disjoint_union_left.mpr ⟨hs, ht⟩).mono_left (Γ.supp_add s t)
  smul_mem' c s hs := Disjoint.mono_left (Γ.supp_smul c s) hs

/-- A section belongs to `Γ.van j C` if and only if its support does not meet `C`. -/
theorem mem_van {j : ℤ} {C : Set E} {s : Γ.X j} :
    s ∈ Γ.van j C ↔ Disjoint (Γ.supp s) C := Iff.rfl

private theorem supp_neg {j : ℤ} (s : Γ.X j) : Γ.supp (-s) ⊆ Γ.supp s := by
  simpa using Γ.supp_smul (-1) s

private theorem supp_sub {j : ℤ} (s t : Γ.X j) : Γ.supp (s - t) ⊆ Γ.supp s ∪ Γ.supp t := by
  rw [sub_eq_add_neg]
  exact (Γ.supp_add s (-t)).trans (union_subset_union_right _ (Γ.supp_neg t))

/-- The differentials preserve the sections whose support does not meet a set. -/
theorem d_mem_van {i j : ℤ} {C : Set E} {s : Γ.X i} (h : s ∈ Γ.van i C) :
    Γ.d i j s ∈ Γ.van j C := Disjoint.mono_left (Γ.supp_d i j s) h

/-- If the support of a section does not meet `C'`, then it does not meet any subset `C` of `C'`. -/
theorem van_anti {j : ℤ} {C C' : Set E} (h : C ⊆ C') : Γ.van j C' ≤ Γ.van j C :=
  fun _ hs ↦ Disjoint.mono_right h hs

/-- The support of a section does not meet a union if and only if it meets neither of the sets. -/
theorem van_union (j : ℤ) (C C' : Set E) : Γ.van j (C ∪ C') = Γ.van j C ⊓ Γ.van j C' := by
  ext s
  exact disjoint_union_right

/- Cutting along disjoint compact pieces of the support. -/
private theorem exists_cut [T2Space E] {j : ℤ} (s : Γ.X j) (K K' : Set E)
    (hK : IsCompact (Γ.supp s ∩ K)) (hK' : IsCompact (Γ.supp s ∩ K'))
    (h : Disjoint (Γ.supp s ∩ K) (Γ.supp s ∩ K')) :
    ∃ v : Γ.X j, Γ.supp v ⊆ Γ.supp s ∧ s - v ∈ Γ.van j K ∧ v ∈ Γ.van j K' := by
  obtain ⟨P, Q, hP, hQ, hKP, hKQ, hPQ⟩ := SeparatedNhds.of_isCompact_isCompact hK hK' h
  obtain ⟨v, hv, hvP, hvQ⟩ := Γ.cut s P Q hP hQ (hPQ.mono_left inter_subset_right)
  have hs : Γ.supp (s - v) ⊆ Γ.supp s :=
    (Γ.supp_sub s v).trans (union_subset subset_rfl hv)
  refine ⟨v, hv, ?_, ?_⟩
  · exact Set.disjoint_left.mpr fun x hx hxK ↦ Set.disjoint_left.mp hvP hx (hKP ⟨hs hx, hxK⟩)
  · exact Set.disjoint_left.mpr fun x hx hxK ↦ Set.disjoint_left.mp hvQ hx (hKQ ⟨hv hx, hxK⟩)

/-- Sections vanishing near the intersection of two closed sets are sums of sections vanishing
near each of them. -/
theorem van_inter [T2Space E] (j : ℤ) {C C' : Set E} (hC : IsClosed C) (hC' : IsClosed C') :
    Γ.van j (C ∩ C') = Γ.van j C ⊔ Γ.van j C' := by
  refine le_antisymm (fun s hs ↦ ?_)
    (sup_le (Γ.van_anti inter_subset_left) (Γ.van_anti inter_subset_right))
  obtain ⟨v, -, h1, h2⟩ := Γ.exists_cut s C C' ((Γ.isCompact_supp s).inter_right hC)
    ((Γ.isCompact_supp s).inter_right hC')
    (Set.disjoint_left.mpr fun x hx hx' ↦ Set.disjoint_left.mp hs hx.1 ⟨hx.2, hx'.2⟩)
  exact Submodule.mem_sup.mpr ⟨s - v, h1, v, h2, by abel⟩

section Sys

variable {B : Type} [TopologicalSpace B]

/- Vanishing near the slices of a closed relation is an open condition. -/
private theorem eventually_mem_van {T : B → Set E} (hT : IsClosed {p : B × E | p.2 ∈ T p.1}) {j : ℤ}
    {b : B} (s : Γ.X j) (h : s ∈ Γ.van j (T b)) : ∀ᶠ b' in 𝓝 b, s ∈ Γ.van j (T b') := by
  have := (Γ.isCompact_supp s).eventually_forall_of_forall_eventually (x₀ := b)
    (P := fun b' e ↦ e ∉ T b') fun e he ↦
      hT.isOpen_compl.eventually_mem (show (b, e) ∈ {p : B × E | p.2 ∈ T p.1}ᶜ from
        Set.disjoint_left.mp h he)
  filter_upwards [this] with b' h
  exact Set.disjoint_left.mpr h

/-- The section complex over `B` of the cohomology with compact supports of the slices of a
closed relation. -/
abbrev family (T : B → Set E) (hT : IsClosed {p : B × E | p.2 ∈ T p.1}) :
    SectionComplex k B where
  X := Γ.X
  d := Γ.d
  d_comp_d := Γ.d_comp_d
  V b j := Γ.van j (T b)
  d_mem := Γ.d_mem_van
  open_V _ _ s hs := by exact Γ.eventually_mem_van hT s hs

private theorem isClosed_slice {T : B → Set E} (hT : IsClosed {p : B × E | p.2 ∈ T p.1}) (b : B) :
    IsClosed (T b) := hT.preimage (Continuous.prodMk_right b)

/-- The union of two closed relations is closed. -/
theorem isClosed_union {T₁ T₂ : B → Set E} (h₁ : IsClosed {p : B × E | p.2 ∈ T₁ p.1})
    (h₂ : IsClosed {p : B × E | p.2 ∈ T₂ p.1}) :
    IsClosed {p : B × E | p.2 ∈ T₁ p.1 ∪ T₂ p.1} := h₁.union h₂

/-- The intersection of two closed relations is closed. -/
theorem isClosed_inter {T₁ T₂ : B → Set E} (h₁ : IsClosed {p : B × E | p.2 ∈ T₁ p.1})
    (h₂ : IsClosed {p : B × E | p.2 ∈ T₂ p.1}) :
    IsClosed {p : B × E | p.2 ∈ T₁ p.1 ∩ T₂ p.1} := h₁.inter h₂

/-- The section complex of the stalks of a soft complex. -/
abbrev stalks [T2Space E] : SectionComplex k E :=
  Γ.family (fun e ↦ {e}) (isClosed_eq continuous_snd continuous_fst)

/-- The stalk cohomology is finite dimensional and constant along `S` near `e`, in every
degree. -/
def LocConst [T2Space E] (S : Set E) (e : E) : Prop := ∀ j, (Γ.stalks.sys j).IsLocSys S e

/-- Local constancy along `S` near `e` passes to the subsets of `S`. -/
theorem LocConst.mono [T2Space E] {Γ : SoftComplex k E} {S S' : Set E} {e : E}
    (h : Γ.LocConst S e) (hS : S' ⊆ S) : Γ.LocConst S' e := fun j ↦
  (h j).mono (nhdsWithin_mono e hS)

variable {S : Set B} {b₀ : B}

/- The Mayer–Vietoris short exact sequence for two closed relations. -/
private theorem exists_shortExact_union [T2Space E] {T₁ T₂ : B → Set E}
    (h₁ : IsClosed {p : B × E | p.2 ∈ T₁ p.1}) (h₂ : IsClosed {p : B × E | p.2 ∈ T₂ p.1}) :
    ∃ (φ : SectionComplex.Hom (Γ.family (fun b ↦ T₁ b ∪ T₂ b) (isClosed_union h₁ h₂))
        ((Γ.family T₁ h₁).prod (Γ.family T₂ h₂)))
      (ψ : SectionComplex.Hom ((Γ.family T₁ h₁).prod (Γ.family T₂ h₂))
        (Γ.family (fun b ↦ T₁ b ∩ T₂ b) (isClosed_inter h₁ h₂))),
      SectionComplex.ShortExact φ ψ := by
  let φ : SectionComplex.Hom (Γ.family (fun b ↦ T₁ b ∪ T₂ b) (isClosed_union h₁ h₂))
      ((Γ.family T₁ h₁).prod (Γ.family T₂ h₂)) :=
    { f := fun j ↦ LinearMap.id.prod LinearMap.id
      comm := fun _ _ _ ↦ rfl
      map_V := fun {b j s} hs ↦ ⟨Γ.van_anti subset_union_left hs,
        Γ.van_anti subset_union_right hs⟩ }
  let ψ : SectionComplex.Hom ((Γ.family T₁ h₁).prod (Γ.family T₂ h₂))
      (Γ.family (fun b ↦ T₁ b ∩ T₂ b) (isClosed_inter h₁ h₂)) :=
    { f := fun j ↦ LinearMap.fst k (Γ.X j) (Γ.X j) - LinearMap.snd k (Γ.X j) (Γ.X j)
      comm := fun i j s ↦ (map_sub (Γ.d i j) s.1 s.2).symm
      map_V := fun {b j s} hs ↦ sub_mem (Γ.van_anti inter_subset_left hs.1)
        (Γ.van_anti inter_subset_right hs.2) }
  refine ⟨φ, ψ, ?_, ?_, ?_, ?_⟩
  · exact fun j s ↦ sub_self (a := (s : Γ.X j))
  · exact fun {b j s} hs ↦ (Γ.van_union j (T₁ b) (T₂ b)).ge ⟨hs.1, hs.2⟩
  · rintro b j ⟨g₁, g₂⟩ hg
    change g₁ - g₂ ∈ Γ.van j (T₁ b ∩ T₂ b) at hg
    rw [Γ.van_inter j (isClosed_slice h₁ b) (isClosed_slice h₂ b)] at hg
    obtain ⟨v₁, hv₁, v₂, hv₂, h⟩ := Submodule.mem_sup.mp hg
    refine ⟨g₁ - v₁, ?_, ?_⟩
    · change g₁ - (g₁ - v₁) ∈ _
      rwa [sub_sub_cancel]
    · change g₂ - (g₁ - v₁) ∈ _
      have : g₂ - (g₁ - v₁) = -v₂ := by
        rw [← sub_add_cancel g₁ g₂, ← h]
        abel
      rw [this]
      exact neg_mem hv₂
  · exact fun b j h ↦ ⟨(h, 0), by change h - (h - 0) ∈ _; simp⟩

/-- Mayer–Vietoris for two closed relations: the cohomology of the union is locally constant when
that of the two pieces and of their intersection are. -/
theorem isLocSys_union [T2Space E] {T₁ T₂ : B → Set E}
    (h₁ : IsClosed {p : B × E | p.2 ∈ T₁ p.1}) (h₂ : IsClosed {p : B × E | p.2 ∈ T₂ p.1})
    (l₁ : ∀ j, ((Γ.family T₁ h₁).sys j).IsLocSys S b₀)
    (l₂ : ∀ j, ((Γ.family T₂ h₂).sys j).IsLocSys S b₀)
    (l : ∀ j, ((Γ.family (fun b ↦ T₁ b ∩ T₂ b) (isClosed_inter h₁ h₂)).sys j).IsLocSys S b₀)
    (j : ℤ) : ((Γ.family (fun b ↦ T₁ b ∪ T₂ b) (isClosed_union h₁ h₂)).sys j).IsLocSys S b₀ := by
  obtain ⟨φ, ψ, e⟩ := Γ.exists_shortExact_union h₁ h₂
  exact e.isLocSys_left (fun j ↦ SectionComplex.isLocSys_prod (l₁ j) (l₂ j)) l j

/-- Mayer–Vietoris for two closed relations: the cohomology of the union vanishes in degrees greater
than `c + 1` when that of the two pieces does and that of their intersection vanishes in degrees
greater than `c`. -/
theorem vanishAt_union [T2Space E] {T₁ T₂ : B → Set E}
    (h₁ : IsClosed {p : B × E | p.2 ∈ T₁ p.1}) (h₂ : IsClosed {p : B × E | p.2 ∈ T₂ p.1}) {c : ℤ}
    (v₁ : (Γ.family T₁ h₁).VanishAt (c + 1) b₀) (v₂ : (Γ.family T₂ h₂).VanishAt (c + 1) b₀)
    (v : (Γ.family (fun b ↦ T₁ b ∩ T₂ b) (isClosed_inter h₁ h₂)).VanishAt c b₀) :
    (Γ.family (fun b ↦ T₁ b ∪ T₂ b) (isClosed_union h₁ h₂)).VanishAt (c + 1) b₀ := by
  obtain ⟨φ, ψ, e⟩ := Γ.exists_shortExact_union h₁ h₂
  exact e.vanishAt_left (SectionComplex.vanishAt_prod v₁ v₂) v

end Sys

/-- The subcomplex of sections with support in a set. -/
abbrev restrict (O : Set E) : SoftComplex k E where
  X j := Γ.van j Oᶜ
  d i j := (Γ.d i j).restrict fun _ hs ↦ Γ.d_mem_van hs
  d_comp_d i j l s := Subtype.ext (Γ.d_comp_d i j l s)
  supp s := Γ.supp s.1
  isCompact_supp s := Γ.isCompact_supp s.1
  supp_zero j := Γ.supp_zero j
  supp_add s t := Γ.supp_add s.1 t.1
  supp_smul c s := Γ.supp_smul c s.1
  supp_d i j s := Γ.supp_d i j s.1
  cut s P Q hP hQ h := by
    obtain ⟨v, h1, h2, h3⟩ := Γ.cut s.1 P Q hP hQ h
    exact ⟨⟨v, Disjoint.mono_left h1 s.2⟩, h1, h2, h3⟩

private theorem mem_van_compl {j : ℤ} {O : Set E} {s : Γ.X j} : s ∈ Γ.van j Oᶜ ↔ Γ.supp s ⊆ O :=
  disjoint_compl_right_iff_subset

section Open

variable {B : Type} [TopologicalSpace B] {S : Set B} {b₀ : B}

/- The Mayer–Vietoris short exact sequence for sections supported in two open sets. -/
private theorem exists_shortExact_restrict_union [T2Space E] {O₁ O₂ : Set E} (hO₁ : IsOpen O₁)
    (hO₂ : IsOpen O₂) {T : B → Set E} (hT : IsClosed {p : B × E | p.2 ∈ T p.1}) :
    ∃ (φ : SectionComplex.Hom ((Γ.restrict (O₁ ∩ O₂)).family T hT)
        (((Γ.restrict O₁).family T hT).prod ((Γ.restrict O₂).family T hT)))
      (ψ : SectionComplex.Hom (((Γ.restrict O₁).family T hT).prod ((Γ.restrict O₂).family T hT))
        ((Γ.restrict (O₁ ∪ O₂)).family T hT)), SectionComplex.ShortExact φ ψ := by
  have a₁ (j) : Γ.van j (O₁ ∩ O₂)ᶜ ≤ Γ.van j O₁ᶜ :=
    Γ.van_anti (compl_subset_compl.mpr inter_subset_left)
  have a₂ (j) : Γ.van j (O₁ ∩ O₂)ᶜ ≤ Γ.van j O₂ᶜ :=
    Γ.van_anti (compl_subset_compl.mpr inter_subset_right)
  have b₁ (j) : Γ.van j O₁ᶜ ≤ Γ.van j (O₁ ∪ O₂)ᶜ :=
    Γ.van_anti (compl_subset_compl.mpr subset_union_left)
  have b₂ (j) : Γ.van j O₂ᶜ ≤ Γ.van j (O₁ ∪ O₂)ᶜ :=
    Γ.van_anti (compl_subset_compl.mpr subset_union_right)
  let φ : SectionComplex.Hom ((Γ.restrict (O₁ ∩ O₂)).family T hT)
      (((Γ.restrict O₁).family T hT).prod ((Γ.restrict O₂).family T hT)) :=
    { f := fun j ↦ (Submodule.inclusion (a₁ j)).prod (-Submodule.inclusion (a₂ j))
      comm := fun i j s ↦ Prod.ext rfl (Subtype.ext (map_neg (Γ.d i j) s.1).symm)
      map_V := fun {b j s} hs ↦ ⟨hs, neg_mem
        (show Submodule.inclusion (a₂ j) s ∈ (Γ.restrict O₂).van j (T b) from hs)⟩ }
  let ψ : SectionComplex.Hom (((Γ.restrict O₁).family T hT).prod ((Γ.restrict O₂).family T hT))
      ((Γ.restrict (O₁ ∪ O₂)).family T hT) :=
    { f := fun j ↦ (Submodule.inclusion (b₁ j)).coprod (Submodule.inclusion (b₂ j))
      comm := fun i j s ↦ Subtype.ext (map_add (Γ.d i j) s.1.1 s.2.1).symm
      map_V := fun {b j s} hs ↦ add_mem
        (show Submodule.inclusion (b₁ j) s.1 ∈ (Γ.restrict (O₁ ∪ O₂)).van j (T b) from hs.1)
        (show Submodule.inclusion (b₂ j) s.2 ∈ (Γ.restrict (O₁ ∪ O₂)).van j (T b) from hs.2) }
  refine ⟨φ, ψ, ?_, ?_, ?_, ?_⟩
  · exact fun j s ↦ Subtype.ext (add_neg_cancel s.1)
  · exact fun {b j s} hs ↦ hs.1
  · rintro b j ⟨g₁, g₂⟩ hg
    change Disjoint (Γ.supp (g₁.1 + g₂.1)) (T b) at hg
    have h₁ : Γ.supp g₁.1 ⊆ O₁ := Γ.mem_van_compl.mp g₁.2
    have h₂ : Γ.supp g₂.1 ⊆ O₂ := Γ.mem_van_compl.mp g₂.2
    have h : Γ.supp g₁.1 ∩ T b ⊆ O₂ := by
      intro x hx
      by_contra hx₂
      have : x ∈ Γ.supp (g₁.1 + g₂.1) ∪ Γ.supp g₂.1 := by
        have := Γ.supp_sub (g₁.1 + g₂.1) g₂.1
        rw [add_sub_cancel_right] at this
        exact this hx.1
      rcases this with h | h
      · exact Set.disjoint_left.mp hg h hx.2
      · exact hx₂ (h₂ h)
    obtain ⟨v, hv, hv₁, hv₂⟩ := Γ.exists_cut g₁.1 (T b) O₂ᶜ
      ((Γ.isCompact_supp _).inter_right (isClosed_slice hT b))
      ((Γ.isCompact_supp _).inter_right hO₂.isClosed_compl)
      (Set.disjoint_left.mpr fun x hx hx' ↦ hx'.2 (h hx))
    refine ⟨⟨v, Γ.mem_van_compl.mpr (subset_inter (hv.trans h₁) (Γ.mem_van_compl.mp hv₂))⟩,
      hv₁, ?_⟩
    change g₂.1 - -v ∈ Γ.van j (T b)
    have : g₂.1 - -v = (g₁.1 + g₂.1) - (g₁.1 - v) := by abel
    rw [this]
    exact sub_mem (show _ ∈ Γ.van j (T b) from hg) hv₁
  · intro b j h
    have hh : Γ.supp h.1 ⊆ O₁ ∪ O₂ := Γ.mem_van_compl.mp h.2
    obtain ⟨v, hv, hv₁, hv₂⟩ := Γ.exists_cut h.1 O₂ᶜ O₁ᶜ
      ((Γ.isCompact_supp _).inter_right hO₂.isClosed_compl)
      ((Γ.isCompact_supp _).inter_right hO₁.isClosed_compl)
      (Set.disjoint_left.mpr fun x hx hx' ↦ (hh hx.1).elim hx'.2 hx.2)
    refine ⟨(⟨v, hv₂⟩, ⟨h.1 - v, hv₁⟩), ?_⟩
    change h.1 - (v + (h.1 - v)) ∈ Γ.van j (T b)
    simp

/- Mayer–Vietoris for two open sets: the cohomology of sections supported in the union is
locally constant when it is for the two sets and for their intersection. -/
private theorem isLocSys_restrict_union [T2Space E] {O₁ O₂ : Set E} (hO₁ : IsOpen O₁)
    (hO₂ : IsOpen O₂) {T : B → Set E} (hT : IsClosed {p : B × E | p.2 ∈ T p.1})
    (l₁ : ∀ j, (((Γ.restrict O₁).family T hT).sys j).IsLocSys S b₀)
    (l₂ : ∀ j, (((Γ.restrict O₂).family T hT).sys j).IsLocSys S b₀)
    (l : ∀ j, (((Γ.restrict (O₁ ∩ O₂)).family T hT).sys j).IsLocSys S b₀) (j : ℤ) :
    (((Γ.restrict (O₁ ∪ O₂)).family T hT).sys j).IsLocSys S b₀ := by
  obtain ⟨φ, ψ, e⟩ := Γ.exists_shortExact_restrict_union hO₁ hO₂ hT
  exact e.isLocSys_right l (fun j ↦ SectionComplex.isLocSys_prod (l₁ j) (l₂ j)) j

/- Mayer–Vietoris for two open sets: vanishing. -/
private theorem vanishAt_restrict_union [T2Space E] {O₁ O₂ : Set E} (hO₁ : IsOpen O₁)
    (hO₂ : IsOpen O₂) {T : B → Set E} (hT : IsClosed {p : B × E | p.2 ∈ T p.1}) {c : ℤ}
    (v₁ : ((Γ.restrict O₁).family T hT).VanishAt c b₀)
    (v₂ : ((Γ.restrict O₂).family T hT).VanishAt c b₀)
    (v : ((Γ.restrict (O₁ ∩ O₂)).family T hT).VanishAt c b₀) :
    ((Γ.restrict (O₁ ∪ O₂)).family T hT).VanishAt c b₀ := by
  obtain ⟨φ, ψ, e⟩ := Γ.exists_shortExact_restrict_union hO₁ hO₂ hT
  exact e.vanishAt_right v (SectionComplex.vanishAt_prod v₁ v₂)

end Open

/-- The direct image with proper supports: the same sections, with the images of the supports. -/
abbrev map {E' : Type} [TopologicalSpace E'] (F : E → E') (hF : Continuous F) :
    SoftComplex k E' where
  X := Γ.X
  d := Γ.d
  d_comp_d := Γ.d_comp_d
  supp s := F '' Γ.supp s
  isCompact_supp s := (Γ.isCompact_supp s).image hF
  supp_zero j := by rw [Γ.supp_zero, image_empty]
  supp_add s t := (image_mono (Γ.supp_add s t)).trans (image_union _ _ _).subset
  supp_smul c s := image_mono (Γ.supp_smul c s)
  supp_d i j s := image_mono (Γ.supp_d i j s)
  cut s P Q hP hQ h := by
    obtain ⟨v, h1, h2, h3⟩ := Γ.cut s (F ⁻¹' P) (F ⁻¹' Q) (hP.preimage hF) (hQ.preimage hF)
      (Set.disjoint_left.mpr fun x hx hx' ↦
        Set.disjoint_left.mp h ⟨mem_image_of_mem F hx.1, hx.2⟩ hx')
    refine ⟨v, image_mono h1, ?_, ?_⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ hx'
      exact Set.disjoint_left.mp h2 hx hx'
    · rw [Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ hx'
      exact Set.disjoint_left.mp h3 hx hx'

/-- `F '' Γ.supp s` avoids `C` iff `Γ.supp s` avoids `F ⁻¹' C` (`Set.disjoint_image_left`). -/
theorem mem_van_map {E' : Type} [TopologicalSpace E'] (F : E → E') (hF : Continuous F)
    {j : ℤ} {C : Set E'} {s : Γ.X j} : s ∈ (Γ.map F hF).van j C ↔ s ∈ Γ.van j (F ⁻¹' C) := by
  change Disjoint (F '' Γ.supp s) C ↔ Disjoint (Γ.supp s) (F ⁻¹' C)
  exact Set.disjoint_image_left

/-- The sections with support in an open set, as a soft complex on that open subspace. -/
abbrev onOpen (O : Set E) (hO : IsOpen O) : SoftComplex k O where
  X j := Γ.van j Oᶜ
  d i j := (Γ.d i j).restrict fun _ hs ↦ Γ.d_mem_van hs
  d_comp_d i j l s := Subtype.ext (Γ.d_comp_d i j l s)
  supp s := Subtype.val ⁻¹' Γ.supp s.1
  isCompact_supp s := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
      inter_eq_right.mpr (Γ.mem_van_compl.mp s.2)]
    exact Γ.isCompact_supp s.1
  supp_zero j := by
    change Subtype.val ⁻¹' Γ.supp (0 : Γ.X j) = ∅
    rw [Γ.supp_zero, preimage_empty]
  supp_add s t := preimage_mono (Γ.supp_add s.1 t.1)
  supp_smul c s := preimage_mono (Γ.supp_smul c s.1)
  supp_d i j s := preimage_mono (Γ.supp_d i j s.1)
  cut s P Q hP hQ h := by
    obtain ⟨v, h1, h2, h3⟩ := Γ.cut s.1 (Subtype.val '' P) (Subtype.val '' Q)
      (hO.isOpenMap_subtype_val _ hP) (hO.isOpenMap_subtype_val _ hQ) (by
        rw [Set.disjoint_left]
        rintro _ ⟨hx, x, hx', rfl⟩ ⟨y, hy, hxy⟩
        obtain rfl := Subtype.ext hxy
        exact Set.disjoint_left.mp h ⟨hx, hx'⟩ hy)
    refine ⟨⟨v, Disjoint.mono_left h1 s.2⟩, preimage_mono h1, ?_, ?_⟩
    · exact Set.disjoint_left.mpr fun x hx hx' ↦
        Set.disjoint_left.mp h2 hx (mem_image_of_mem _ hx')
    · exact Set.disjoint_left.mpr fun x hx hx' ↦
        Set.disjoint_left.mp h3 hx (mem_image_of_mem _ hx')

section Functoriality

/-- The direct image is functorial. -/
theorem map_map {E' E'' : Type} [TopologicalSpace E'] [TopologicalSpace E''] (F : E → E')
    (hF : Continuous F) (G : E' → E'') (hG : Continuous G) :
    (Γ.map F hF).map G hG = Γ.map (G ∘ F) (hG.comp hF) := by
  simp only [map, image_image]
  rfl

section Embedding

variable [T2Space E] {E' : Type} [TopologicalSpace E'] [T2Space E'] {F : E → E'}

private theorem stalks_V_map_apply (hF : IsEmbedding F) (e : E) (j : ℤ) :
    (Γ.map F hF.continuous).stalks.V (F e) j = Γ.stalks.V e j := by
  ext s
  change s ∈ (Γ.map F hF.continuous).van j {F e} ↔ s ∈ Γ.van j {e}
  rw [mem_van_map, ← image_singleton, hF.injective.preimage_image]

private theorem stalks_Z_map_apply (hF : IsEmbedding F) (e : E) (j : ℤ) :
    ((Γ.map F hF.continuous).stalks.sys j).Z (F e) = (Γ.stalks.sys j).Z e := by
  change Submodule.comap _ _ = Submodule.comap _ _
  rw [stalks_V_map_apply _ hF]

private theorem stalks_N_map_apply (hF : IsEmbedding F) (e : E) (j : ℤ) :
    ((Γ.map F hF.continuous).stalks.sys j).N (F e) = (Γ.stalks.sys j).N e := by
  change _ ⊔ _ = _ ⊔ _
  rw [stalks_V_map_apply _ hF]

/-- Local constancy is transported by an embedding. -/
theorem LocConst.map {Γ : SoftComplex k E} {S : Set E} {e : E} (h : Γ.LocConst S e)
    (hF : IsEmbedding F) : (Γ.map F hF.continuous).LocConst (F '' S) (F e) := by
  intro j
  have : Nonempty E := ⟨e⟩
  have hinv (x : E) : Function.invFun F (F x) = x := Function.leftInverse_invFun hF.injective x
  have hS : ∀ᶠ e' in 𝓝[F '' S] (F e), ∃ x, F x = e' :=
    eventually_mem_nhdsWithin.mono fun _ ⟨x, _, hx⟩ ↦ ⟨x, hx⟩
  refine StalkSystem.IsLocSys.transfer (H' := Γ.stalks.sys j) (S' := S) LinearMap.id
    (Function.invFun F) (by rw [hinv]; exact h j) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hinv, ← hF.map_nhdsWithin_eq, tendsto_map'_iff]
    have : Function.invFun F ∘ F = id := funext hinv
    rw [this]
    exact tendsto_id
  · filter_upwards [hS]
    rintro _ ⟨x, rfl⟩ m hm
    rw [hinv]
    exact (Γ.stalks_Z_map_apply hF x j).le hm
  · intro m hm
    rw [hinv]
    exact (Γ.stalks_Z_map_apply hF e j).le hm
  · filter_upwards [hS]
    rintro _ ⟨x, rfl⟩ m hm
    rw [hinv]
    exact (Γ.stalks_N_map_apply hF x j).le hm
  · filter_upwards [hS]
    rintro _ ⟨x, rfl⟩ m _ hm
    rw [hinv] at hm
    exact (Γ.stalks_N_map_apply hF x j).ge hm
  · intro m _ hm
    rw [hinv] at hm
    exact (Γ.stalks_N_map_apply hF e j).ge hm
  · intro m hm
    rw [hinv] at hm ⊢
    refine ⟨m, (Γ.stalks_Z_map_apply hF e j).ge hm, ?_⟩
    change m - m ∈ (Γ.stalks.sys j).N e
    rw [sub_self]
    exact zero_mem _

/-- Vanishing of the stalk cohomology at a point is transported by an embedding. -/
theorem vanishAt_map_apply (hF : IsEmbedding F) {c : ℤ} {e : E}
    (h : Γ.stalks.VanishAt c e) : (Γ.map F hF.continuous).stalks.VanishAt c (F e) := by
  intro j hj
  rw [stalks_Z_map_apply _ hF, stalks_N_map_apply _ hF]
  exact h j hj

omit [T2Space E] in
private theorem Z_le_N_of_notMem_range (hF : Continuous F) {e' : E'} (he' : e' ∉ range F) (j : ℤ) :
    ((Γ.map F hF).stalks.sys j).Z e' ≤ ((Γ.map F hF).stalks.sys j).N e' := by
  intro s _
  refine (Γ.map F hF).stalks.V_le_N ?_
  change s ∈ (Γ.map F hF).van j {e'}
  rw [mem_van_map, mem_van, preimage_singleton_eq_empty.mpr he']
  exact disjoint_empty _

omit [T2Space E] in
/-- The stalk cohomology of a direct image is locally constant, near a point outside the range,
along a set which does not meet the range. -/
theorem locConst_map_of_notMem_range (hF : Continuous F) {S' : Set E'}
    (hS' : ∀ e' ∈ S', e' ∉ range F) {e' : E'} (he' : e' ∉ range F) :
    (Γ.map F hF).LocConst S' e' := fun j ↦
  StalkSystem.isLocSys_of_le (Γ.Z_le_N_of_notMem_range hF he' j)
    (eventually_mem_nhdsWithin.mono fun x hx ↦ Γ.Z_le_N_of_notMem_range hF (hS' x hx) j)

/-- The stalk cohomology of the direct image under an embedding vanishes in degrees greater than
`c` if that of `Γ` does. -/
theorem vanishAt_map (hF : IsEmbedding F) {c : ℤ} (h : ∀ e, Γ.stalks.VanishAt c e)
    (e' : E') : (Γ.map F hF.continuous).stalks.VanishAt c e' := by
  by_cases he' : e' ∈ range F
  · obtain ⟨e, rfl⟩ := he'
    exact Γ.vanishAt_map_apply hF (h e)
  · exact fun j _ ↦ Γ.Z_le_N_of_notMem_range hF.continuous he' j

end Embedding

end Functoriality

section OpenRestriction

variable {B : Type} [T2Space E] [TopologicalSpace B] [T2Space B]

omit [T2Space E] in
/- The stalks of a direct image are the cohomology with compact supports of the fibres. -/
private theorem stalks_map (F : E → B) (hF : Continuous F) :
    (Γ.map F hF).stalks = Γ.family (fun b ↦ F ⁻¹' {b})
      (isClosed_eq (hF.comp continuous_snd) continuous_fst) := by
  have h (b : B) (j : ℤ) : (Γ.map F hF).van j {b} = Γ.van j (F ⁻¹' {b}) := by
    ext s
    exact Γ.mem_van_map F hF
  simp only [stalks, family, h]

/- Sections can be cut to an open set containing the part of their support near a closed set. -/
private theorem exists_restrict {O C : Set E} (hO : IsOpen O) (hC : IsClosed C) {j : ℤ} (s : Γ.X j)
    (h : Γ.supp s ∩ C ⊆ O) : ∃ v ∈ Γ.van j Oᶜ, s - v ∈ Γ.van j C := by
  obtain ⟨v, -, h1, h2⟩ := Γ.exists_cut s C Oᶜ ((Γ.isCompact_supp s).inter_right hC)
    ((Γ.isCompact_supp s).inter_right hO.isClosed_compl)
    (Set.disjoint_left.mpr fun x hx hx' ↦ hx'.2 (h hx))
  exact ⟨v, h2, h1⟩

variable {T : B → Set E} {hT : IsClosed {p : B × E | p.2 ∈ T p.1}} {O : Set E}

omit [T2Space B] in
/- Near a slice contained in the open set, exactness can be tested on all sections. -/
private theorem mem_N_restrict (hO : IsOpen O) {j : ℤ} {b : B} (hb : T b ⊆ O)
    {s : (Γ.restrict O).X j} :
    s ∈ (((Γ.restrict O).family T hT).sys j).N b ↔ s.1 ∈ ((Γ.family T hT).sys j).N b := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := (((Γ.restrict O).family T hT).mem_N (sub_add_cancel j 1)).mp h
    exact ((Γ.family T hT).mem_N (sub_add_cancel j 1)).mpr ⟨t.1, ht⟩
  · intro h
    obtain ⟨t, ht⟩ := ((Γ.family T hT).mem_N (sub_add_cancel j 1)).mp h
    obtain ⟨v, hv, hv'⟩ := Γ.exists_restrict hO (isClosed_slice hT b) t
      (inter_subset_right.trans hb)
    refine (((Γ.restrict O).family T hT).mem_N (sub_add_cancel j 1)).mpr ⟨⟨v, hv⟩, ?_⟩
    change s.1 - Γ.d (j - 1) j v ∈ Γ.van j (T b)
    have := add_mem ht (Γ.d_mem_van (j := j) hv')
    rwa [map_sub, sub_add_sub_cancel] at this

omit [T2Space B] in
private theorem exists_Z_restrict (hO : IsOpen O) {j : ℤ} {b : B} (hb : T b ⊆ O) {s : Γ.X j}
    (hs : s ∈ ((Γ.family T hT).sys j).Z b) :
    ∃ v : (Γ.restrict O).X j, v ∈ (((Γ.restrict O).family T hT).sys j).Z b ∧
      s - v.1 ∈ ((Γ.family T hT).sys j).N b := by
  obtain ⟨v, hv, hv'⟩ := Γ.exists_restrict hO (isClosed_slice hT b) s (inter_subset_right.trans hb)
  refine ⟨⟨v, hv⟩, ?_, (Γ.family T hT).V_le_N hv'⟩
  change Γ.d j (j + 1) v ∈ Γ.van (j + 1) (T b)
  have h1 : Γ.d j (j + 1) s ∈ Γ.van (j + 1) (T b) := hs
  have h2 := sub_mem h1 (Γ.d_mem_van (j := j + 1) hv')
  rwa [map_sub, sub_sub_cancel] at h2

variable {S : Set B} {b₀ : B}

omit [T2Space B] in
/- Sections supported in an open set containing the nearby slices have the same cohomology. -/
private theorem isLocSys_of_restrict (hO : IsOpen O) (hS : ∀ᶠ b in 𝓝[S] b₀, T b ⊆ O) (h₀ : T b₀ ⊆ O)
    {j : ℤ} (h : (((Γ.restrict O).family T hT).sys j).IsLocSys S b₀) :
    ((Γ.family T hT).sys j).IsLocSys S b₀ := by
  refine StalkSystem.IsLocSys.transfer' (H' := ((Γ.restrict O).family T hT).sys j) (S' := S)
    (Γ.van j Oᶜ).subtype id h tendsto_id ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun m hm ↦ hm
  · exact hS.mono fun b hb m hm ↦ (Γ.mem_N_restrict hO hb).mp hm
  · exact fun m hm ↦ (Γ.mem_N_restrict hO h₀).mp hm
  · exact hS.mono fun b hb m _ hm ↦ (Γ.mem_N_restrict hO hb).mpr hm
  · exact hS.mono fun b hb m hm ↦ Γ.exists_Z_restrict hO hb hm
  · exact fun m hm ↦ Γ.exists_Z_restrict hO h₀ hm

omit [T2Space B] in
private theorem vanishAt_of_restrict (hO : IsOpen O) (h₀ : T b₀ ⊆ O) {c : ℤ}
    (h : ((Γ.restrict O).family T hT).VanishAt c b₀) : (Γ.family T hT).VanishAt c b₀ := by
  intro j hj s hs
  obtain ⟨v, hv, hv'⟩ := Γ.exists_Z_restrict hO h₀ hs
  have := (Γ.mem_N_restrict hO h₀).mp (h j hj hv)
  simpa using add_mem hv' this

variable {F : E → B} (hF : Continuous F)

/-- Over an open set `W` of the base, the local constancy of the stalk cohomology of a direct image
can be checked on the sections supported over `W`. -/
theorem locConst_map_of_restrict {W : Set B} (hW : IsOpen W) (hb₀ : b₀ ∈ W)
    (h : ((Γ.restrict (F ⁻¹' W)).map F hF).LocConst S b₀) : (Γ.map F hF).LocConst S b₀ := by
  unfold LocConst at h ⊢
  rw [stalks_map] at h ⊢
  intro j
  have hsub (b : B) (hb : b ∈ W) : F ⁻¹' {b} ⊆ F ⁻¹' W := fun e he ↦ by
    rw [Set.mem_preimage, Set.mem_singleton_iff] at he
    rwa [Set.mem_preimage, he]
  have hW' : ∀ᶠ b in 𝓝[S] b₀, F ⁻¹' {b} ⊆ F ⁻¹' W :=
    (Filter.Eventually.filter_mono nhdsWithin_le_nhds (hW.mem_nhds hb₀)).mono hsub
  exact Γ.isLocSys_of_restrict (T := fun b ↦ F ⁻¹' {b}) (hW.preimage hF) hW' (hsub b₀ hb₀) (h j)

/-- Over an open set `W` of the base, the vanishing of the stalk cohomology of a direct image can
be checked on the sections supported over `W`. -/
theorem vanishAt_map_of_restrict {W : Set B} (hW : IsOpen W) (hb₀ : b₀ ∈ W) {c : ℤ}
    (h : ((Γ.restrict (F ⁻¹' W)).map F hF).stalks.VanishAt c b₀) :
    (Γ.map F hF).stalks.VanishAt c b₀ := by
  rw [stalks_map] at h ⊢
  exact Γ.vanishAt_of_restrict (T := fun b ↦ F ⁻¹' {b}) (hW.preimage hF)
    (Set.preimage_mono (singleton_subset_iff.mpr hb₀)) h

/-- Mayer–Vietoris for direct images of sections supported in open sets: local constancy for two
open sets and their intersection implies local constancy for their union. -/
theorem locConst_map_restrict_union {O₁ O₂ : Set E} (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂)
    (h₁ : ((Γ.restrict O₁).map F hF).LocConst S b₀) (h₂ : ((Γ.restrict O₂).map F hF).LocConst S b₀)
    (h : ((Γ.restrict (O₁ ∩ O₂)).map F hF).LocConst S b₀) :
    ((Γ.restrict (O₁ ∪ O₂)).map F hF).LocConst S b₀ := by
  unfold LocConst at h₁ h₂ h ⊢
  rw [stalks_map] at h₁ h₂ h ⊢
  exact Γ.isLocSys_restrict_union hO₁ hO₂ _ h₁ h₂ h

/-- Mayer–Vietoris for direct images of sections supported in open sets: vanishing for two open
sets and their intersection implies vanishing for their union. -/
theorem vanishAt_map_restrict_union {O₁ O₂ : Set E} (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂)
    {c : ℤ} (h₁ : ((Γ.restrict O₁).map F hF).stalks.VanishAt c b₀)
    (h₂ : ((Γ.restrict O₂).map F hF).stalks.VanishAt c b₀)
    (h : ((Γ.restrict (O₁ ∩ O₂)).map F hF).stalks.VanishAt c b₀) :
    ((Γ.restrict (O₁ ∪ O₂)).map F hF).stalks.VanishAt c b₀ := by
  rw [stalks_map] at h₁ h₂ h ⊢
  exact Γ.vanishAt_restrict_union hO₁ hO₂ _ h₁ h₂ h

omit [T2Space E] in
/-- Sections with empty support have no cohomology. -/
theorem Z_le_N_map_restrict_empty (b : B) (j : ℤ) :
    (((Γ.restrict ∅).map F hF).stalks.sys j).Z b ≤
      (((Γ.restrict ∅).map F hF).stalks.sys j).N b := by
  rw [stalks_map]
  intro s _
  refine SectionComplex.V_le_N _ ?_
  exact Set.disjoint_left.mpr fun x hx _ ↦ Γ.mem_van_compl.mp s.2 hx

/-- Local constancy passes to the sections supported in an open set. -/
theorem LocConst.onOpen {Γ : SoftComplex k E} {S : Set E} {O : Set E} (hO : IsOpen O)
    {x : O} (h : Γ.LocConst S x) : (Γ.onOpen O hO).LocConst (Subtype.val ⁻¹' S) x := by
  have hsub (y : O) : ({y.1} : Set E) ⊆ O := singleton_subset_iff.mpr y.2
  -- the stalks of the restriction to `O` are those of the sections supported in `O`
  have hV (y : O) (j : ℤ) (s : (Γ.onOpen O hO).X j) : s ∈ (Γ.onOpen O hO).stalks.V y j ↔
      s.1 ∈ Γ.stalks.V y.1 j := by
    change Disjoint (Subtype.val ⁻¹' Γ.supp s.1) {y} ↔ Disjoint (Γ.supp s.1) {y.1}
    rw [Set.disjoint_singleton_right, Set.disjoint_singleton_right]
    exact Iff.rfl
  have hZ (y : O) (j : ℤ) (s : (Γ.onOpen O hO).X j) :
      s ∈ ((Γ.onOpen O hO).stalks.sys j).Z y ↔ s.1 ∈ (Γ.stalks.sys j).Z y.1 :=
    hV y (j + 1) ((Γ.onOpen O hO).d j (j + 1) s)
  have hN (y : O) (j : ℤ) (s : (Γ.onOpen O hO).X j) :
      s ∈ ((Γ.onOpen O hO).stalks.sys j).N y ↔ s.1 ∈ (Γ.stalks.sys j).N y.1 := by
    rw [← Γ.mem_N_restrict (T := fun e ↦ {e})
      (hT := isClosed_eq continuous_snd continuous_fst) hO (hsub y)]
    rw [(Γ.onOpen O hO).stalks.mem_N (sub_add_cancel j 1),
      ((Γ.restrict O).stalks).mem_N (sub_add_cancel j 1)]
    exact exists_congr fun t ↦ hV y j (s - (Γ.onOpen O hO).d (j - 1) j t)
  intro j
  refine StalkSystem.IsLocSys.transfer (H' := Γ.stalks.sys j) (S' := S) (Γ.van j Oᶜ).subtype
    Subtype.val (h j) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, eventually_mem_nhdsWithin⟩
  · exact Eventually.of_forall fun y m hm ↦ (hZ y j m).mp hm
  · exact fun m hm ↦ (hZ x j m).mp hm
  · exact Eventually.of_forall fun y m hm ↦ (hN y j m).mp hm
  · exact Eventually.of_forall fun y m _ hm ↦ (hN y j m).mpr hm
  · exact fun m _ hm ↦ (hN x j m).mpr hm
  · intro m hm
    obtain ⟨v, hv, hv'⟩ := Γ.exists_Z_restrict (T := fun e ↦ {e})
      (hT := isClosed_eq continuous_snd continuous_fst) hO (hsub x) hm
    exact ⟨v, (hZ x j v).mpr hv, hv'⟩

/-- Vanishing of the stalk cohomology passes to the sections supported in an open set. -/
theorem vanishAt_onOpen {O : Set E} (hO : IsOpen O) (x : O) {c : ℤ}
    (h : Γ.stalks.VanishAt c x.1) : (Γ.onOpen O hO).stalks.VanishAt c x := by
  have hV (j : ℤ) (s : (Γ.onOpen O hO).X j) : s ∈ (Γ.onOpen O hO).stalks.V x j ↔
      s.1 ∈ Γ.stalks.V x.1 j := by
    change Disjoint (Subtype.val ⁻¹' Γ.supp s.1) {x} ↔ Disjoint (Γ.supp s.1) {x.1}
    rw [Set.disjoint_singleton_right, Set.disjoint_singleton_right]
    exact Iff.rfl
  intro j hj s hs
  have h1 : s.1 ∈ (Γ.stalks.sys j).N x.1 := h j hj ((hV (j + 1) _).mp hs)
  rw [← Γ.mem_N_restrict (T := fun e ↦ {e})
      (hT := isClosed_eq continuous_snd continuous_fst) hO (singleton_subset_iff.mpr x.2)] at h1
  rw [((Γ.restrict O).stalks).mem_N (sub_add_cancel j 1)] at h1
  rw [(Γ.onOpen O hO).stalks.mem_N (sub_add_cancel j 1)]
  obtain ⟨t, ht⟩ := h1
  exact ⟨t, (hV j (s - (Γ.onOpen O hO).d (j - 1) j t)).mpr ht⟩

omit [T2Space E] [T2Space B] in
/-- The direct image of the restriction of `Γ` to an open subspace is the direct image of the
sections supported in this open set. -/
theorem map_onOpen {O : Set E} (hO : IsOpen O) {G : O → B} (hG : Continuous G)
    (h : ∀ x : O, G x = F x) : (Γ.onOpen O hO).map G hG = (Γ.restrict O).map F hF := by
  have hs {j : ℤ} (s : Γ.van j Oᶜ) : G '' (Subtype.val ⁻¹' Γ.supp s.1) = F '' Γ.supp s.1 := by
    ext b
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (h x).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, Γ.mem_van_compl.mp s.2 hx⟩, hx, h _⟩
  simp only [map, onOpen, restrict, hs]

end OpenRestriction

end SoftComplex

end MathlibExt.AlgebraicGeometry.ConstructibleDirectImage.Internal
