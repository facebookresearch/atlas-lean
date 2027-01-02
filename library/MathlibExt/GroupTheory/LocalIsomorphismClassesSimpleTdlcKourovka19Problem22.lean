/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Countable
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Order.Zorn
import Mathlib.Tactic.DeriveCountable
import Mathlib.Topology.Algebra.FilterBasis
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Compactness.Bases
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Connected.TotallyDisconnected

/-! # Local isomorphism classes of compactly generated simple tdlc groups

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Problem 19.22 (P.-E. Caprace) (not read; unverified).
UnsolvedMath record
UM-00701570 (`KOU-19.22`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Groups in `𝒮` are Hausdorff topological groups in `Type`; compactly generated means generated as a
group by a compact subset; topologically simple means nontrivial with no closed normal subgroups
other than `⊥` and `⊤`. Local isomorphism is an isomorphism of topological groups between open
subgroups (`≃ₜ*`). "Uncountably many classes" is stated as an uncountable family of groups in `𝒮`
that are pairwise not locally isomorphic.
-/

namespace MathlibExt.GroupTheory.LocalIsomorphismClassesSimpleTdlcKourovka19Problem22Wanted

@[expose] public section

/-- **Caprace's class $\mathcal{S}$.** A group $G$ with a topology belongs to the class
$\mathcal{S}$ when it is a topological group that is Hausdorff, totally disconnected, locally
compact and not discrete, is generated as a group by some compact subset, and is topologically
simple: $G$ is nontrivial and its only closed normal subgroups are the trivial subgroup and $G$
itself. -/
def IsInClassS (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  IsTopologicalGroup G ∧ T2Space G ∧ TotallyDisconnectedSpace G ∧ LocallyCompactSpace G ∧
    ¬ DiscreteTopology G ∧ (∃ K : Set G, IsCompact K ∧ Subgroup.closure K = ⊤) ∧ Nontrivial G ∧
    ∀ N : Subgroup G, N.Normal → IsClosed (N : Set G) → N = ⊥ ∨ N = ⊤

/-- Two topological groups are locally isomorphic: they contain open subgroups that are isomorphic
as topological groups. -/
def LocallyIsomorphic (G H : Type) [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] :
    Prop :=
  ∃ (U : OpenSubgroup G) (V : OpenSubgroup H), Nonempty ((U : Subgroup G) ≃ₜ* (V : Subgroup H))

/-- **Caprace's problem on local isomorphism classes (Kourovka 19.22).** The statement that the
groups in Caprace's class $\mathcal{S}$ fall into uncountably many local isomorphism classes: there
is a family $(G_i)_{i \in I}$ of groups in $\mathcal{S}$, indexed by an uncountable set $I$, such
that $G_i$ and $G_j$ are not locally isomorphic whenever $i \ne j$. -/
def uncountablyManyLocalIsomorphismClasses : Prop :=
  ∃ (ι : Type) (_ : Uncountable ι) (G : ι → Type) (_ : ∀ i, Group (G i))
    (_ : ∀ i, TopologicalSpace (G i)),
    (∀ i, IsInClassS (G i)) ∧ ∀ i j, i ≠ j → ¬ LocallyIsomorphic (G i) (G j)

end

open TopologicalSpace Function

/- A noncommutative group admitting no factorisation by two commuting nontrivial subgroups. -/
def Rigid (K : Type) [Group K] : Prop :=
  (∃ x y : K, x * y ≠ y * x) ∧
    ∀ (A B : Type) [Group A] [Group B] (p : A × B →* K), Surjective p →
      (∀ a, p (a, 1) = 1) ∨ ∀ b, p (1, b) = 1

/- Some compact open subgroup has `K` as an abstract direct factor. -/
def Factor (K G : Type) [Group K] [Group G] [TopologicalSpace G] : Prop :=
  ∃ (H : Type) (_ : Group H) (f : K × H →* G),
    Injective f ∧ IsCompact (Set.range f) ∧ IsOpen (Set.range f)

/- Every open subgroup admits a compact open subgroup with this factor. -/
def Recurs (K G : Type) [Group K] [Group G] [TopologicalSpace G] : Prop :=
  ∀ U : OpenSubgroup G, Factor K (U : Subgroup G)

variable {K L A B G H : Type} [Group K] [Group L] [Group A] [Group B] [Group G] [Group H]

lemma projected_dichotomy (h : Rigid L) (e : K × A ≃* L × B) :
    (∀ k, (e (k, 1)).1 = 1) ∨ ∀ a, (e (1, a)).1 = 1 := by
  exact h.2 K A ((MonoidHom.fst L B).comp e.toMonoidHom) fun l =>
    ⟨e.symm (l, 1), by simp⟩

lemma fst_indep (e : K × A ≃* L × B) (h : ∀ a, (e (1, a)).1 = 1) (k : K) (a : A) :
    (e (k, a)).1 = (e (k, 1)).1 := by
  have eq : (k, a) = (k, (1 : A)) * (1, a) := by simp
  rw [eq, map_mul, Prod.fst_mul, h, mul_one]

lemma rigid_left (hk : Rigid K) (hl : Rigid L) (e : K × A ≃* L × B)
    (hne : ¬ Nonempty (K ≃* L)) : ∀ k, (e (k, 1)).1 = 1 := by
  rcases projected_dichotomy hl e with h | h
  · exact h
  exfalso
  rcases projected_dichotomy hk e.symm with h' | h'
  · have hone (l : L) : l = 1 := by
      have t := fst_indep e h (e.symm (l, 1)).1 (e.symm (l, 1)).2
      rw [Prod.mk.eta, e.apply_symm_apply, h'] at t
      change l = (e 1).1 at t
      simpa using t
    obtain ⟨x, y, hne'⟩ := hl.1
    exact hne' (by rw [hone x, hone y])
  · apply hne
    let p := ((MonoidHom.fst L B).comp e.toMonoidHom).comp (MonoidHom.inl K A)
    have h₁ : LeftInverse (fun l => (e.symm (l, 1)).1) p := by
      intro k
      change (e.symm ((e (k, 1)).1, 1)).1 = k
      rw [← fst_indep e.symm h' _ (e (k, 1)).2, Prod.mk.eta, e.symm_apply_apply]
    have h₂ : RightInverse (fun l => (e.symm (l, 1)).1) p := by
      intro l
      change (e ((e.symm (l, 1)).1, 1)).1 = l
      rw [← fst_indep e h _ (e.symm (l, 1)).2, Prod.mk.eta, e.apply_symm_apply]
    exact ⟨MulEquiv.ofBijective p ⟨h₁.injective, h₂.surjective⟩⟩

lemma factors_commute (hk : Rigid K) (hl : Rigid L) (hne : ¬ Nonempty (K ≃* L))
    (f : K × A →* G) (g : L × B →* G) (hf : Injective f) (hg : Injective g)
    (hfg : Set.range f = Set.range g) (k : K) (l : L) :
    f (k, 1) * g (l, 1) = g (l, 1) * f (k, 1) := by
  have eq : f.range = g.range := SetLike.coe_injective hfg
  let e := ((MonoidHom.ofInjective hf).trans (MulEquiv.subgroupCongr eq)).trans
    (MonoidHom.ofInjective hg).symm
  have he (x : K × A) : g (e x) = f x :=
    congrArg Subtype.val ((MonoidHom.ofInjective hg).apply_symm_apply
      ((MulEquiv.subgroupCongr eq) (MonoidHom.ofInjective hf x)))
  rw [← he, ← map_mul, ← map_mul]
  apply congrArg g
  exact Prod.ext (by simp [rigid_left hk hl e hne]) (by simp)

variable [TopologicalSpace G] [TopologicalSpace H]

lemma Recurs.transfer (hk : Recurs K G) (h : LocallyIsomorphic G H) : Factor K H := by
  obtain ⟨U, V, ⟨e⟩⟩ := h
  obtain ⟨A, gA, f, hf, hc, ho⟩ := hk U
  let i := (V : Subgroup H).subtype.comp e.toMulEquiv.toMonoidHom
  have hi : Injective i := Subtype.val_injective.comp e.injective
  have hi' : Continuous i := continuous_subtype_val.comp e.continuous
  have ho' : IsOpenMap i := V.isOpen.isOpenMap_subtype_val.comp e.toHomeomorph.isOpenMap
  refine ⟨A, gA, i.comp f, hi.comp hf, ?_⟩
  change IsCompact (Set.range (i ∘ f)) ∧ IsOpen (Set.range (i ∘ f))
  rw [Set.range_comp]
  exact ⟨hc.image hi', ho' _ ho⟩

lemma factors_countable [SecondCountableTopology G] [IsTopologicalGroup G] [T2Space G]
    {ι : Type} (D : ι → Type) [∀ i, Group (D i)] (hd : ∀ i, Rigid (D i))
    (hne : ∀ i j, i ≠ j → ¬ Nonempty (D i ≃* D j)) (h : ∀ i, Factor (D i) G) :
    Countable ι := by
  choose M gM f hf hc ho using h
  have hb := isBasis_countableBasis G
  choose s hs using fun i => eq_sUnion_finset_of_isTopologicalBasis_of_isCompact_open
    _ hb _ (hc i) (ho i)
  have hsep (i : ι) : ∃ u v : countableBasis G,
      (∃ k : D i, f i (k, 1) ∈ (u : Set G)) ∧ (∃ k : D i, f i (k, 1) ∈ (v : Set G)) ∧
      ∀ x ∈ (u : Set G), ∀ y ∈ (v : Set G), x * y ≠ y * x := by
    obtain ⟨k, l, hkl⟩ := (hd i).1
    let S := {p : G × G | p.1 * p.2 ≠ p.2 * p.1}
    have hS : IsOpen S := isOpen_ne_fun (continuous_fst.mul continuous_snd)
      (continuous_snd.mul continuous_fst)
    have hm : (f i (k, 1), f i (l, 1)) ∈ S := by
      intro he
      change f i (k, 1) * f i (l, 1) = f i (l, 1) * f i (k, 1) at he
      rw [← map_mul, ← map_mul] at he
      exact hkl (congrArg Prod.fst (hf i he))
    obtain ⟨_, ⟨u, hu, v, hv, rfl⟩, hp, ht⟩ := (hb.prod hb).exists_subset_of_mem_open hm hS
    exact ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨k, hp.1⟩, ⟨l, hp.2⟩, fun x hx y hy => ht (a := (x, y)) ⟨hx, hy⟩⟩
  choose u v hu hv huv using hsep
  suffices Injective (fun i => (s i, v i)) from this.countable
  intro i j he
  obtain ⟨hes, hev⟩ := Prod.mk.inj he
  by_contra hij
  obtain ⟨k, hk⟩ := hu i
  obtain ⟨l, hl⟩ := hv j
  rw [← hev] at hl
  exact huv i _ hk _ hl (factors_commute (hd i) (hd j) (hne i j hij) (f i) (f j) (hf i)
    (hf j) (by rw [hs i, hs j, hes]) k l)

lemma independent_uncountable {ι : Type} [Uncountable ι] (R : ι → ι → Prop)
    [Std.Symm R] (h : ∀ j, {i | ¬ R i j}.Countable) :
    ∃ S : Set ι, Uncountable S ∧ S.Pairwise R := by
  obtain ⟨S, hS, hm⟩ := zorn_subset {s : Set ι | s.Pairwise R} (by
    intro c hc hc'
    exact ⟨⋃₀ c, (Set.pairwise_sUnion hc'.directedOn).mpr fun _ ha => hc ha,
      fun _ ha => Set.subset_sUnion_of_mem ha⟩)
  refine ⟨S, not_countable_iff.mp ?_, hS⟩
  intro hc
  have hb := (Set.countable_coe_iff.mp hc).biUnion (fun j _ => h j)
  apply Uncountable.not_countable (α := ι)
  apply Set.countable_univ_iff.mp
  apply ((Set.countable_coe_iff.mp hc).union hb).mono
  intro i _
  by_contra hi
  have hnew : (insert i S).Pairwise R := Set.Pairwise.insert_of_symm hS (by
    intro j hj _
    by_contra hbad
    exact hi (.inr (Set.mem_iUnion₂.mpr ⟨j, hj, hbad⟩)))
  exact hi (.inl (hm hnew (Set.subset_insert i S) (Set.mem_insert i S)))

lemma of_recurrent_factors {ι : Type} [Uncountable ι]
    (D G : ι → Type) [∀ i, Group (D i)] [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    (hd : ∀ i, Rigid (D i)) (hne : ∀ i j, i ≠ j → ¬ Nonempty (D i ≃* D j))
    (hr : ∀ i, Recurs (D i) (G i)) (hc : ∀ i, SecondCountableTopology (G i))
    (hs : ∀ i, IsInClassS (G i)) : uncountablyManyLocalIsomorphismClasses := by
  let R := fun i j => ¬ LocallyIsomorphic (G i) (G j)
  have : Std.Symm R := ⟨by
    rintro i j h ⟨U, V, ⟨e⟩⟩
    exact h ⟨V, U, ⟨e.symm⟩⟩⟩
  have hcount (j : ι) : {i | ¬ R i j}.Countable := by
    have := (hs j).1
    have := (hs j).2.1
    have := hc j
    apply Set.countable_coe_iff.mp
    exact factors_countable (G := G j) (fun i : {i | ¬ R i j} => D i.val)
      (fun i => hd i.val) (fun i k hik => hne _ _ (fun he => hik (Subtype.ext he)))
      (fun i => (hr _).transfer (not_not.mp i.property))
  obtain ⟨S, hu, hp⟩ := independent_uncountable R hcount
  exact ⟨S, hu, fun i => G i.val, inferInstance, inferInstance, fun i => hs _,
    fun i j hij => hp i.property j.property (fun he => hij (Subtype.ext he))⟩

open scoped commutatorElement

abbrev Bit := Multiplicative (ZMod 2)

lemma bit_eq {x y : Bit} (hx : x ≠ 1) (hy : y ≠ 1) : x = y := by
  have h : ∀ a b : Fin 2, a ≠ 0 → b ≠ 0 → a = b := by decide
  exact h x y hx hy

lemma character_eq {i χ : K →* Bit} (hi : i ≠ 1) (hle : ∀ k, χ k = 1 → i k = 1) :
    i = χ := by
  have hrev (k : K) (hk : i k = 1) : χ k = 1 := by
    by_contra hn
    apply hi
    refine MonoidHom.ext fun g => ?_
    change i g = 1
    by_cases hg : χ g = 1
    · exact hle g hg
    have he := hle (g * k⁻¹) (by rw [map_mul, map_inv, bit_eq hg hn, mul_inv_cancel])
    simpa [hk] using he
  refine MonoidHom.ext fun k => ?_
  by_cases h : i k = 1
  · exact h.trans (hrev k h).symm
  exact bit_eq h (fun he => h (hle k he))

/- A character with a kernel generated by two nontrivial commuting factors. -/
def SplitChar (χ : K →* Bit) : Prop :=
  ∃ (A B : Type) (_ : Group A) (_ : Group B) (p : A × B →* K),
    (∀ g, (∃ x, p x = g) ↔ χ g = 1) ∧ (∃ a, p (a, 1) ≠ 1) ∧ ∃ b, p (1, b) ≠ 1

lemma SplitChar.map {χ : K →* Bit} (hc : SplitChar χ) (e : K ≃* L) :
    SplitChar (e.monoidHomCongrLeft χ) := by
  obtain ⟨A, B, ga, gb, p, hp, ⟨a, ha⟩, ⟨b, hb⟩⟩ := hc
  refine ⟨A, B, ga, gb, e.toMonoidHom.comp p, ?_, ⟨a, ?_⟩, b, ?_⟩
  · intro g
    change (∃ x, e (p x) = g) ↔ χ (e.symm g) = 1
    rw [← hp]
    exact exists_congr fun _ => e.eq_symm_apply.symm
  · exact fun h => ha (e.injective (h.trans (map_one e).symm))
  · exact fun h => hb (e.injective (h.trans (map_one e).symm))

/- A local commutator test for `g`, inside a pair of branches controlled by `i`. -/
def TestAt (g : K) (i : K →* Bit) : Prop :=
  ∃ t u : K, (∀ χ : K →* Bit, χ t = 1 ∧ χ u = 1) ∧ ¬ Commute g ⁅t, u⁆ ∧
    ∀ a, i a ≠ 1 → Commute (a * t⁻¹ * a⁻¹) u

/- Binary root characters with connected triple relations and local commutator tests. -/
structure RootCode (K : Type) [Group K] where
  chars : Set (K →* Bit)
  nonzero : ∀ i ∈ chars, i ≠ 1
  nonempty : chars.Nonempty
  split : ∀ i ∈ chars, SplitChar i
  connected : ∀ P : (K →* Bit) → Prop,
    (∀ i ∈ chars, ∀ j ∈ chars, i * j ∈ chars → P i → P j) →
    ∀ i ∈ chars, ∀ j ∈ chars, P i → P j
  test_flip : ∀ i ∈ chars, ∀ g, i g ≠ 1 → TestAt g i
  test_ne : ∀ g, g ≠ 1 → ∃ i ∈ chars, TestAt g i

lemma test_kills (p : A × B →* K) (χ : K →* Bit) (hp : ∀ g, χ g = 1 → ∃ x, p x = g)
    {a : A} {b : B} {i : K →* Bit} (ha : i (p (a, 1)) ≠ 1) (hb : TestAt (p (1, b)) i) :
    False := by
  obtain ⟨t, u, ht, hne, hc⟩ := hb
  obtain ⟨x, rfl⟩ := hp t (ht χ).1
  obtain ⟨y, rfl⟩ := hp u (ht χ).2
  have he : ⁅⁅p x, p (a, 1)⁆, p y⁆ = ⁅p x, p y⁆ := by
    have h := (hc _ ha).eq
    rw [commutatorElement_def (p x) (p (a, 1)), mul_assoc (p x), mul_assoc (p x)]
    generalize p (a, 1) * (p x)⁻¹ * (p (a, 1))⁻¹ = z at h ⊢
    rw [commutatorElement_def, commutatorElement_def, mul_inv_rev, mul_assoc (p x) z, h]
    simp [mul_assoc]
  apply hne
  rw [← he, ← map_commutatorElement, ← map_commutatorElement]
  apply Commute.map _ p
  unfold Commute SemiconjBy
  exact Prod.ext (by simp) (by simp [commutatorElement_def, mul_assoc])

lemma RootCode.no_split (C : RootCode K) {χ : K →* Bit} (hχ : χ ∉ C.chars) :
    ¬ SplitChar χ := by
  rintro ⟨A, B, ga, gb, p, hp, ⟨a, ha⟩, ⟨b, hb⟩⟩
  let P := fun i : K →* Bit => ∃ a : A, i (p (a, 1)) ≠ 1
  let Q := fun i : K →* Bit => ∃ b : B, i (p (1, b)) ≠ 1
  have hor (i) (hi : i ∈ C.chars) : P i ∨ Q i := by
    by_contra! hn
    apply hχ
    suffices i = χ from this ▸ hi
    refine character_eq (C.nonzero i hi) fun g hg => ?_
    obtain ⟨⟨x, y⟩, rfl⟩ := (hp _).mpr hg
    have h₁ : i (p (x, 1)) = 1 := by_contra fun h => hn.1 ⟨x, h⟩
    have h₂ : i (p (1, y)) = 1 := by_contra fun h => hn.2 ⟨y, h⟩
    rw [show (x, y) = (x, (1 : B)) * (1, y) by simp, map_mul, map_mul, h₁, h₂, one_mul]
  have hex (i) (hi : i ∈ C.chars) (h : P i) (h' : Q i) : False := by
    obtain ⟨x, hx⟩ := h
    obtain ⟨y, hy⟩ := h'
    exact test_kills p χ (fun g => (hp g).mpr) hx (C.test_flip _ hi _ hy)
  have hconn := C.connected P (by
    intro i hi j hj hij hpi
    by_contra hnj
    obtain ⟨x, hx⟩ := hpi
    obtain ⟨y, hy⟩ := (hor j hj).resolve_left hnj
    have he : j (p (x, 1)) = 1 := by_contra fun h => hnj ⟨x, h⟩
    have hf : i (p (1, y)) = 1 := by_contra fun h => hex _ hi ⟨x, hx⟩ ⟨y, h⟩
    exact hex _ hij ⟨x, by simpa [he] using hx⟩ ⟨y, by simpa [hf] using hy⟩)
  obtain ⟨i, hi, hti⟩ := C.test_ne _ ha
  obtain ⟨j, hj, htj⟩ := C.test_ne _ hb
  rcases hor i hi with h | ⟨y, hy⟩
  · obtain ⟨x, hx⟩ := hconn i hi j hj h
    exact test_kills p χ (fun g => (hp g).mpr) hx htj
  · let q : B × A →* K := p.comp MulEquiv.prodComm.toMonoidHom
    have hq (g) (hg : χ g = 1) : ∃ x, q x = g := by
      obtain ⟨⟨x, z⟩, h⟩ := (hp g).mpr hg
      exact ⟨(z, x), h⟩
    exact test_kills q χ hq (a := y) (b := a) (i := i) hy hti

lemma RootCode.rigid (C : RootCode K) : Rigid K := by
  have h₁ : (1 : K →* Bit) ∉ C.chars := fun h => C.nonzero _ h rfl
  refine ⟨?_, ?_⟩
  · obtain ⟨i, hi⟩ := C.nonempty
    obtain ⟨g, hg⟩ : ∃ g, i g ≠ 1 := by
      by_contra! h
      exact C.nonzero i hi (MonoidHom.ext h)
    obtain ⟨t, u, _, h, _⟩ := C.test_flip i hi g hg
    exact ⟨g, ⁅t, u⁆, h⟩
  · intro A B ga gb p hp
    by_contra! h
    exact C.no_split h₁ ⟨A, B, ga, gb, p, fun g => iff_of_true (hp g) rfl, h⟩

lemma RootCode.transport (C : RootCode K) (D : RootCode L) (e : K ≃* L) :
    e.monoidHomCongrLeft '' C.chars = D.chars := by
  apply Set.Subset.antisymm
  · rintro _ ⟨i, hi, rfl⟩
    exact by_contra fun h => D.no_split h ((C.split i hi).map e)
  · intro j hj
    have hm : e.symm.monoidHomCongrLeft j ∈ C.chars := by
      by_contra h
      exact C.no_split h ((D.split j hj).map e.symm)
    refine ⟨_, hm, MonoidHom.ext fun x => ?_⟩
    change j (e (e.symm x)) = j x
    rw [e.apply_symm_apply]

namespace Marked

open Equiv

abbrev Plane := ℤ × Fin 3

def shift : Perm Plane where
  toFun p := (p.1 + 1, p.2)
  invFun p := (p.1 - 1, p.2)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

def fibres (s : ℤ → Perm (Fin 3)) : Perm Plane where
  toFun p := (p.1, s p.1 p.2)
  invFun p := (p.1, (s p.1).symm p.2)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

def button (n : ℕ) : Perm Plane := fibres fun k => if k = n then swap 0 1 else 1

def signal (f : ℕ → Bool) : Perm Plane := fibres fun k => if f k.toNat then swap 1 2 else 1

lemma shift_button (n : ℕ) : shift * button n * shift⁻¹ = button (n + 1) := by
  apply Perm.ext
  rintro ⟨k, i⟩
  have eq : k - 1 = n ↔ k = ((n + 1 : ℕ) : ℤ) := by omega
  change (k - 1 + 1, (if k - 1 = n then swap (0 : Fin 3) 1 else 1) i) =
    (k, (if k = ((n + 1 : ℕ) : ℤ) then swap (0 : Fin 3) 1 else 1) i)
  simp only [sub_add_cancel, eq]

lemma signal_commute (f : ℕ → Bool) (n : ℕ) : Commute (button n) (signal f) ↔ f n = false := by
  constructor
  · intro he
    cases h : f n with
    | false => rfl
    | true =>
      have t := congrArg (fun z : Perm Plane => (z (n, 0)).2) he.eq
      have heq : swap (0 : Fin 3) 1 (swap 1 2 0) = 2 := by
        simpa [button, signal, fibres, h] using t
      exact absurd heq (by decide)
  · intro h
    apply Perm.ext
    rintro ⟨k, i⟩
    by_cases hk : k = n
    · subst k
      simp [button, signal, fibres, h]
    · simp [button, signal, fibres, hk]

def letters (f : ℕ → Bool) (k : Fin 3) : Perm Plane :=
  if k = 0 then shift else if k = 1 then button 0 else signal f

abbrev Carrier (f : ℕ → Bool) := Subgroup.closure (Set.range (letters f))

def mark (f : ℕ → Bool) (k : Fin 3) : Carrier f :=
  ⟨letters f k, Subgroup.subset_closure (Set.mem_range_self k)⟩

lemma mark_generates (f : ℕ → Bool) : Subgroup.closure (Set.range (mark f)) = ⊤ := by
  apply top_unique
  rintro ⟨g, hg⟩ htop
  clear htop
  induction hg using Subgroup.closure_induction with
  | mem x h =>
    obtain ⟨k, rfl⟩ := h
    exact Subgroup.subset_closure ⟨k, rfl⟩
  | one => exact Subgroup.one_mem _
  | mul x y hx hy h₁ h₂ => exact Subgroup.mul_mem _ h₁ h₂
  | inv x hx h => exact Subgroup.inv_mem _ h

def lamp (f : ℕ → Bool) : ℕ → Carrier f
  | 0 => mark f 1
  | n + 1 => mark f 0 * lamp f n * (mark f 0)⁻¹

lemma lamp_val (f : ℕ → Bool) (n : ℕ) : (lamp f n).val = button n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change shift * (lamp f n).val * shift⁻¹ = _
    rw [ih, shift_button]

lemma lamp_commute (f : ℕ → Bool) (n : ℕ) : Commute (lamp f n) (mark f 2) ↔ f n = false := by
  rw [← signal_commute]
  unfold Commute SemiconjBy
  rw [← Subtype.val_inj]
  change (lamp f n).val * signal f = signal f * (lamp f n).val ↔ _
  rw [lamp_val]

lemma recover {f g : ℕ → Bool} (F : Carrier f → Carrier g) (hf : Injective F)
    (he : ∀ x k, F (x * mark f k) = F x * mark g k) : f = g := by
  have hinv (x) (k) : F (x * (mark f k)⁻¹) = F x * (mark g k)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, ← he, inv_mul_cancel_right]
  have hmove (n : ℕ) (x) : F (x * lamp f n) = F x * lamp g n := by
    induction n generalizing x with
    | zero => exact he x 1
    | succ n ih => simp only [lamp, ← mul_assoc, hinv, ih, he]
  funext n
  have hiff : f n = false ↔ g n = false := by
    rw [← lamp_commute, ← lamp_commute]
    unfold Commute SemiconjBy
    rw [← hf.eq_iff, he, hmove, show F (lamp f n) = F 1 * lamp g n from by
      simpa using hmove n 1, show F (mark f 2) = F 1 * mark g 2 from by simpa using he 1 2,
      mul_assoc, mul_assoc, mul_right_inj]
  cases h₁ : f n <;> cases h₂ : g n <;> simp_all

lemma infinite_carrier (f : ℕ → Bool) : Infinite (Carrier f) := by
  have h (n : ℕ) : ((mark f 0 ^ n : Carrier f).val (0, 0)).1 = n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Subgroup.coe_mul, Perm.mul_apply]
      change ((mark f 0 ^ n : Carrier f).val (0, 0)).1 + 1 = ((n + 1 : ℕ) : ℤ)
      rw [ih]; simp
  apply Infinite.of_injective (fun n : ℕ => mark f 0 ^ n)
  intro i j he
  have e := (h i).symm.trans ((congrArg (fun z : Carrier f => (z.val (0, 0)).1) he).trans (h j))
  exact Int.ofNat_injective e

end Marked

/- Number of partners of a binary character in additive triples. -/
noncomputable def weight (S : Set K) (x : K) : ℕ := {y ∈ S | x * y ∈ S}.ncard

lemma weight_map (e : K ≃* L) (S : Set K) (x : K) : weight (e '' S) (e x) = weight S x := by
  unfold weight
  rw [← Set.ncard_image_of_injective {y ∈ S | x * y ∈ S} e.injective]
  congr 1
  ext y
  obtain ⟨z, rfl⟩ := e.surjective y
  simp only [Set.mem_ofPred_eq, ← map_mul, e.injective.mem_set_image]

def tag (k : Fin 3) (n : ℕ) := 2 * (7 + 3 * k.val + n)

/- A path of four edges with the three intermediate vertices tagged by the generator. -/
def path (S : Set K) (k : Fin 3) (x y : K) : Prop :=
  ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, weight S p = tag k 0 ∧ weight S q = tag k 1 ∧
    weight S r = tag k 2 ∧ x * p ∈ S ∧ p * q ∈ S ∧ q * r ∈ S ∧ r * y ∈ S

lemma path_map (e : K ≃* L) {S : Set K} {k : Fin 3} {x y : K} (h : path S k x y) :
    path (e '' S) k (e x) (e y) := by
  obtain ⟨p, hp, q, hq, r, hr, h⟩ := h
  refine ⟨e p, Set.mem_image_of_mem _ hp, e q, Set.mem_image_of_mem _ hq, e r,
    Set.mem_image_of_mem _ hr, ?_⟩
  simpa only [weight_map, ← map_mul, e.injective.mem_set_image] using h

/- Character data encoding a three-generator marked group. -/
structure Records (S : Set K) (m : Fin 3 → A) where
  hub : A ↪ K
  identifies : ∀ x, (∃ a, hub a = x) ↔ x ∈ S ∧ weight S x = 12
  reads : ∀ a b k, path S k (hub a) (hub b) ↔ a * m k = b

lemma Records.recover {f g : ℕ → Bool} {S : Set K} {T : Set L}
    (C : Records S (Marked.mark f)) (D : Records T (Marked.mark g))
    (e : K ≃* L) (he : e '' S = T) : f = g := by
  have hex (a) : ∃ b, D.hub b = e (C.hub a) := by
    rw [D.identifies, ← he, weight_map, e.injective.mem_set_image]
    exact (C.identifies _).mp ⟨a, rfl⟩
  choose F hF using hex
  apply Marked.recover F
  · intro x y h
    exact C.hub.injective (e.injective (by rw [← hF, ← hF, h]))
  · intro x k
    symm
    rw [← D.reads, hF, hF, ← he]
    exact path_map e ((C.reads _ _ _).mpr rfl)

namespace Decorated

/- Four-edge subdivisions, with private leaves at each intermediate vertex. -/
inductive V (A : Type) where
  | hub (a : A)
  | p (a : A) (k : Fin 3)
  | q (a : A) (k : Fin 3)
  | r (a : A) (k : Fin 3)
  | lp (a : A) (k : Fin 3) (i : Fin (5 + 3 * k.val))
  | lq (a : A) (k : Fin 3) (i : Fin (6 + 3 * k.val))
  | lr (a : A) (k : Fin 3) (i : Fin (7 + 3 * k.val))

open V

variable (m : Fin 3 → A)

def N : V A → Set (V A)
  | hub a => Set.range (p a) ∪ Set.range (fun k => r (a * (m k)⁻¹) k)
  | p a k => insert (hub a) (insert (q a k) (Set.range (lp a k)))
  | q a k => insert (p a k) (insert (r a k) (Set.range (lq a k)))
  | r a k => insert (q a k) (insert (hub (a * m k)) (Set.range (lr a k)))
  | lp a k _ => {p a k}
  | lq a k _ => {q a k}
  | lr a k _ => {r a k}

def side : V A → Bool
  | hub _ | q _ _ | lp _ _ _ | lr _ _ _ => true
  | _ => false

lemma opposite {x y : V A} (h : y ∈ N m x) : side x ≠ side y := by
  cases x <;> simp only [N, Set.mem_union, Set.mem_range, Set.mem_insert_iff,
    Set.mem_singleton_iff] at h
  · rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [side]
  all_goals rcases h with rfl | rfl | ⟨_, rfl⟩ <;> simp [side]

lemma reverse {x y : V A} (h : y ∈ N m x) : x ∈ N m y := by
  cases x <;> simp only [N, Set.mem_union, Set.mem_range, Set.mem_insert_iff,
    Set.mem_singleton_iff] at h
  · rcases h with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> simp [N]
  · rcases h with rfl | rfl | ⟨_, rfl⟩ <;> simp [N]
  · rcases h with rfl | rfl | ⟨_, rfl⟩ <;> simp [N]
  · rcases h with rfl | rfl | ⟨_, rfl⟩ <;> simp [N]
  all_goals subst y; simp [N]

lemma finite_N (x : V A) : (N m x).Finite := by
  cases x <;> simp [N, Set.finite_range]

lemma degree_hub (a : A) : (N m (hub a)).ncard = 6 := by
  have h : Disjoint (Set.range (p a)) (Set.range fun k => r (a * (m k)⁻¹) k) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, he⟩
    cases he
  have hp : Injective (p a) := by intro i j he; cases he; rfl
  have hr : Injective (fun k => r (a * (m k)⁻¹) k) := fun _ _ he => (V.r.inj he).2
  rw [N, Set.ncard_union_eq h, Set.ncard_range_of_injective hp, Set.ncard_range_of_injective hr]
  simp

lemma degree_p (a : A) (k : Fin 3) : (N m (p a k)).ncard = 7 + 3 * k.val := by
  have hi : Injective (lp a k) := by intro i j he; cases he; rfl
  rw [N, Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp),
    Set.ncard_range_of_injective hi]
  simp; omega

lemma degree_q (a : A) (k : Fin 3) : (N m (q a k)).ncard = 8 + 3 * k.val := by
  have hi : Injective (lq a k) := by intro i j he; cases he; rfl
  rw [N, Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp),
    Set.ncard_range_of_injective hi]
  simp; omega

lemma degree_r (a : A) (k : Fin 3) : (N m (r a k)).ncard = 9 + 3 * k.val := by
  have hi : Injective (lr a k) := by intro i j he; cases he; rfl
  rw [N, Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp),
    Set.ncard_range_of_injective hi]
  simp; omega

lemma connected (hm : Subgroup.closure (Set.range m) = ⊤) (P : V A → Prop)
    (hs : ∀ x y, y ∈ N m x → P x → P y) (x y : V A) (hx : P x) : P y := by
  have he (u v) (h : v ∈ N m u) : P u ↔ P v := ⟨hs u v h, hs v u (reverse m h)⟩
  have hp (a k) : P (p a k) ↔ P (hub a) := he _ _ (by simp [N])
  have hq (a k) : P (q a k) ↔ P (hub a) := (he _ (p a k) (by simp [N])).trans (hp a k)
  have hr (a k) : P (r a k) ↔ P (hub a) := (he _ (q a k) (by simp [N])).trans (hq a k)
  have hstep (a k) : P (hub (a * m k)) ↔ P (hub a) :=
    (he (r a k) _ (by simp [N])).symm.trans (hr a k)
  have hbase (a : A) : ∀ b, P (hub (b * a)) ↔ P (hub b) := by
    have ha : a ∈ Subgroup.closure (Set.range m) := hm.symm ▸ Subgroup.mem_top a
    induction ha using Subgroup.closure_induction with
    | mem z hz => obtain ⟨k, rfl⟩ := hz; exact fun b => hstep b k
    | one => simp
    | mul a b _ _ ia ib => intro c; rw [← mul_assoc, ib, ia]
    | inv a _ ia => intro b; simpa using (ia (b * a⁻¹)).symm
  have hall (v : V A) : P v ↔ P (hub 1) := by
    have hb (a) : P (hub a) ↔ P (hub 1) := by simpa using hbase a 1
    cases v with
    | hub a => exact hb a
    | p a k => exact (hp a k).trans (hb a)
    | q a k => exact (hq a k).trans (hb a)
    | r a k => exact (hr a k).trans (hb a)
    | lp a k i => exact (he _ (p a k) (by simp [N])).trans ((hp a k).trans (hb a))
    | lq a k i => exact (he _ (q a k) (by simp [N])).trans ((hq a k).trans (hb a))
    | lr a k i => exact (he _ (r a k) (by simp [N])).trans ((hr a k).trans (hb a))
  exact (hall y).mpr ((hall x).mp hx)

variable (c : V A → K →* Bit)

/- Free choice of all binary lamps at a vertex of the tree. -/
def Full : Prop := ∀ f : V A → Bit, ∃ g, ∀ x, c x g = f x

def entries : Set (K →* Bit) := {i | (∃ x, c x = i) ∨ ∃ x y, y ∈ N m x ∧ c x * c y = i}

def onBit : Bit := Multiplicative.ofAdd (1 : ZMod 2)

lemma on_ne : onBit ≠ 1 := by decide

lemma bit_mul (x : Bit) : x * x = 1 := by
  have h : ∀ y : Fin 2, y + y = 0 := by decide
  exact h x

lemma twice (i : K →* Bit) : i * i = 1 := MonoidHom.ext fun x => bit_mul (i x)

lemma cancel (x y : K →* Bit) : x * (x * y) = y := by rw [← mul_assoc, twice, one_mul]

variable {c m}

omit [Group A] in
lemma Full.inj (h : Full c) : Injective c := by
  classical
  intro x y he
  by_contra hn
  obtain ⟨g, hg⟩ := h (fun z => if z = x then onBit else 1)
  have e := DFunLike.congr_fun he g
  simp only [hg, Ne.symm hn, ite_false, ite_true] at e
  exact on_ne e

omit [Group A] in
lemma Full.not_pair (h : Full c) (x y z) : c x ≠ c y * c z := by
  obtain ⟨g, hg⟩ := h (fun _ => onBit)
  intro he
  have e := DFunLike.congr_fun he g
  rw [MonoidHom.mul_apply, hg, hg, hg, bit_mul] at e
  exact on_ne e

omit [Group A] in
lemma Full.ends (h : Full c) {x y a b} (hab : a ≠ b) (he : c x * c y = c a * c b) :
    (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  classical
  by_cases hxa : x = a
  · subst x
    exact .inl ⟨rfl, h.inj (mul_left_cancel he)⟩
  by_cases hya : y = a
  · subst y
    rw [mul_comm, mul_right_inj] at he
    exact .inr ⟨h.inj he, rfl⟩
  obtain ⟨g, hg⟩ := h (fun z => if z = a then onBit else 1)
  have e := DFunLike.congr_fun he g
  simp only [MonoidHom.mul_apply, hg, hxa, hya, Ne.symm hab, ite_false, ite_true, mul_one] at e
  exact (on_ne e.symm).elim

lemma Full.adj (h : Full c) (m : Fin 3 → A) (x y) : c x * c y ∈ entries m c ↔ y ∈ N m x := by
  refine ⟨?_, fun hy => .inr ⟨x, y, hy, rfl⟩⟩
  rintro (⟨z, he⟩ | ⟨a, b, hab, he⟩)
  · exact (h.not_pair z x y he).elim
  have hn : a ≠ b := fun e => opposite m hab (congrArg side e)
  rcases h.ends hn he.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hab
  · exact reverse m hab

lemma Full.edge_ne (h : Full c) {x y} (hy : y ∈ N m x) : c x * c y ≠ 1 := by
  intro he
  rw [← twice (c x), mul_right_inj] at he
  exact opposite m hy (congrArg side (h.inj he.symm))

lemma Full.nonzero (h : Full c) (i) (hi : i ∈ entries m c) : i ≠ 1 := by
  rcases hi with ⟨x, rfl⟩ | ⟨x, y, hy, rfl⟩
  · rw [← twice (c x)]
    exact h.not_pair _ _ _
  exact h.edge_ne hy

lemma Full.edge_partners (h : Full c) {x y} (hy : y ∈ N m x) :
    {z ∈ entries m c | c x * c y * z ∈ entries m c} = {c x, c y} := by
  have hc (a) : c a ∈ entries m c := .inl ⟨a, rfl⟩
  have hv (a b) : c a * c b * c a = c b := by
    rw [mul_comm _ (c a), cancel]
  ext z
  constructor
  · rintro ⟨hz, hz'⟩
    rcases hz' with ⟨w, hw⟩ | ⟨u, v, huv, he⟩
    · rcases hz with ⟨a, rfl⟩ | ⟨a, b, _, rfl⟩
      · rw [mul_comm _ (c a)] at hw
        have h1 : c a * c w = c x * c y := by rw [hw, cancel]
        rcases h.ends (fun e => opposite m hy (congrArg side e)) h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact .inl rfl
        · exact .inr rfl
      · obtain ⟨g, hg⟩ := h (fun _ => onBit)
        have t := DFunLike.congr_fun hw g
        simp only [MonoidHom.mul_apply, hg, bit_mul, one_mul] at t
        exact (on_ne t).elim
    · rcases hz with ⟨a, rfl⟩ | ⟨a, b, hab, rfl⟩
      · obtain ⟨g, hg⟩ := h (fun _ => onBit)
        have t := DFunLike.congr_fun he g
        simp only [MonoidHom.mul_apply, hg, bit_mul, one_mul] at t
        exact (on_ne t.symm).elim
      · obtain ⟨g, hg⟩ := h (fun x => if side x then onBit else 1)
        have hv' (i j) (hj : j ∈ N m i) : (c i * c j) g = onBit := by
          have hne := opposite m hj
          rw [MonoidHom.mul_apply, hg, hg]
          cases h₁ : side i <;> cases h₂ : side j <;> simp_all only [ne_eq, not_true_eq_false,
            Bool.false_eq_true, ite_false, ite_true, one_mul, mul_one]
        have t := DFunLike.congr_fun he g
        rw [hv' u v huv, MonoidHom.mul_apply, hv' x y hy, hv' a b hab, bit_mul] at t
        exact (on_ne t).elim
  · rintro (rfl | rfl)
    · exact ⟨hc _, (hv x y).symm ▸ hc y⟩
    · refine ⟨hc _, ?_⟩
      rw [mul_assoc, twice, mul_one]
      exact hc _

lemma Full.weight_edge (h : Full c) {x y} (hy : y ∈ N m x) :
    weight (entries m c) (c x * c y) = 2 := by
  rw [weight, h.edge_partners hy, Set.ncard_pair]
  exact fun he => opposite m hy (congrArg side (h.inj he))

lemma Full.weight_vertex (h : Full c) (m : Fin 3 → A) (x) :
    weight (entries m c) (c x) = 2 * (N m x).ncard := by
  have eq : {z ∈ entries m c | c x * z ∈ entries m c} =
      c '' N m x ∪ (fun y => c x * c y) '' N m x := by
    ext z
    constructor
    · rintro ⟨hz, hz'⟩
      rcases hz with ⟨y, rfl⟩ | ⟨a, b, hab, rfl⟩
      · exact .inl ⟨y, (h.adj m x y).mp hz', rfl⟩
      · have hm : c x ∈ {z ∈ entries m c | c a * c b * z ∈ entries m c} :=
          ⟨.inl ⟨x, rfl⟩, by rw [mul_comm]; exact hz'⟩
        rw [h.edge_partners hab] at hm
        rcases hm with he | he
        · obtain rfl := h.inj he
          exact .inr ⟨b, hab, rfl⟩
        · obtain rfl := h.inj he
          exact .inr ⟨a, reverse m hab, mul_comm _ _⟩
    · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact ⟨.inl ⟨y, rfl⟩, (h.adj m x y).mpr hy⟩
      · exact ⟨(h.adj m x y).mpr hy, .inl ⟨y, (cancel _ _).symm⟩⟩
  have hd : Disjoint (c '' N m x) ((fun y => c x * c y) '' N m x) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, _, rfl⟩ ⟨b, _, he⟩
    exact h.not_pair a x b he.symm
  have hi : Injective (fun y => c x * c y) := fun _ _ e => h.inj (mul_left_cancel e)
  rw [weight, eq, Set.ncard_union_eq hd ((finite_N m x).image _) ((finite_N m x).image _),
    Set.ncard_image_of_injective _ h.inj, Set.ncard_image_of_injective _ hi, two_mul]

lemma Full.heavy (h : Full c) {i} (hi : i ∈ entries m c) (hw : 2 < weight (entries m c) i) :
    (∃ a, i = c (hub a) ∧ weight (entries m c) i = 12) ∨
    (∃ a k, i = c (p a k) ∧ weight (entries m c) i = tag k 0) ∨
    (∃ a k, i = c (q a k) ∧ weight (entries m c) i = tag k 1) ∨
    (∃ a k, i = c (r a k) ∧ weight (entries m c) i = tag k 2) := by
  rcases hi with ⟨x, rfl⟩ | ⟨x, y, hy, rfl⟩
  · rw [h.weight_vertex] at hw ⊢
    cases x with
    | hub a => exact .inl ⟨a, rfl, by rw [degree_hub]⟩
    | p a k => exact .inr (.inl ⟨a, k, rfl, by rw [degree_p]; rfl⟩)
    | q a k => exact .inr (.inr (.inl ⟨a, k, rfl, by rw [degree_q]; unfold tag; omega⟩))
    | r a k => exact .inr (.inr (.inr ⟨a, k, rfl, by rw [degree_r]; unfold tag; omega⟩))
    | _ => simp [N] at hw
  rw [h.weight_edge hy] at hw
  exact (lt_irrefl _ hw).elim

lemma Full.find_tag (h : Full c) {i} (hi : i ∈ entries m c) (k : Fin 3) (n : ℕ) (hn : n ≤ 2)
    (hw : weight (entries m c) i = tag k n) :
    ∃ a, i = c (if n = 0 then p a k else if n = 1 then q a k else r a k) := by
  unfold tag at hw
  rcases h.heavy hi (by omega) with ⟨a, _, he⟩ | ⟨a, j, rfl, he⟩ | ⟨a, j, rfl, he⟩ |
      ⟨a, j, rfl, he⟩
  · omega
  all_goals
    unfold tag at he
    have hj : j = k := Fin.ext (by omega)
    subst j
    exact ⟨a, by split_ifs <;> first | rfl | omega⟩

lemma Full.records (h : Full c) (m : Fin 3 → A) : Nonempty (Records (entries m c) m) := by
  refine ⟨⟨⟨fun a => c (hub a), fun _ _ he => V.hub.inj (h.inj he)⟩, ?_, ?_⟩⟩
  · intro i
    change (∃ a, c (hub a) = i) ↔ _
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨.inl ⟨hub a, rfl⟩, by rw [h.weight_vertex, degree_hub]⟩
    rintro ⟨hi, hw⟩
    rcases h.heavy hi (by omega) with ⟨a, he, _⟩ | ⟨_, _, _, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, _, he⟩
    · exact ⟨a, he.symm⟩
    all_goals unfold tag at he; omega
  · intro a b k
    change path (entries m c) k (c (hub a)) (c (hub b)) ↔ a * m k = b
    constructor
    · rintro ⟨u, hu, v, hv, w, hw, tu, tv, tw, ha, hb, hc, hd⟩
      obtain ⟨x, rfl⟩ := h.find_tag hu k 0 (by decide) tu
      obtain ⟨y, rfl⟩ := h.find_tag hv k 1 (by decide) tv
      obtain ⟨z, rfl⟩ := h.find_tag hw k 2 (by decide) tw
      simp [h.adj, N] at ha hb hc hd
      grind
    · rintro rfl
      refine ⟨c (p a k), .inl ⟨_, rfl⟩, c (q a k), .inl ⟨_, rfl⟩, c (r a k), .inl ⟨_, rfl⟩,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [h.weight_vertex, degree_p]; rfl
      · rw [h.weight_vertex, degree_q]; unfold tag; omega
      · rw [h.weight_vertex, degree_r]; unfold tag; omega
      all_goals simp [h.adj, N]

lemma connected_entries (hm : Subgroup.closure (Set.range m) = ⊤)
    (P : (K →* Bit) → Prop)
    (ht : ∀ i ∈ entries m c, ∀ j ∈ entries m c, i * j ∈ entries m c → P i → P j)
    (i) (hi : i ∈ entries m c) (j) (hj : j ∈ entries m c) (hp : P i) : P j := by
  have hv (x) : c x ∈ entries m c := .inl ⟨x, rfl⟩
  have ht' (x y) (hy : y ∈ N m x) : P (c x) → P (c y) :=
    ht _ (hv x) _ (hv y) (.inr ⟨x, y, hy, rfl⟩)
  obtain ⟨x, hx⟩ : ∃ x, P (c x) := by
    rcases hi with ⟨x, rfl⟩ | ⟨x, y, hy, rfl⟩
    · exact ⟨x, hp⟩
    exact ⟨x, ht _ (.inr ⟨x, y, hy, rfl⟩) _ (hv x) (by rw [mul_comm, cancel]; exact hv y) hp⟩
  have hall (z) : P (c z) := connected m hm (fun u => P (c u)) ht' x z hx
  rcases hj with ⟨a, rfl⟩ | ⟨a, b, hab, rfl⟩
  · exact hall _
  exact ht _ (hv a) _ (.inr ⟨a, b, hab, rfl⟩) (by rw [cancel]; exact hv b) (hall a)

namespace Tree

open Equiv

variable (m : Fin 3 → A)

/- Two copies of each vertex and oriented edge. -/
abbrev Coord := (V A ⊕ (Σ x : V A, {y // y ∈ N m x})) × Bool
abbrev X := Coord m × Bit
abbrev Ray := ℕ → X m
abbrev Lamp (A : Type) := V A → Bit

def read (i : Coord m) : Lamp A →* Bit :=
  match i.1 with
  | .inl x => Pi.evalMonoidHom (fun _ : V A => Bit) x
  | .inr ⟨x, y⟩ =>
    Pi.evalMonoidHom (fun _ : V A => Bit) x * Pi.evalMonoidHom (fun _ : V A => Bit) y.val

variable {m}

def move (s : Lamp A) (x : X m) : X m := (x.1, read m x.1 s * x.2)

lemma move_one (x : X m) : move 1 x = x := by simp [move]

lemma move_mul (s t : Lamp A) (x : X m) : move (s * t) x = move s (move t x) := by
  simp [move, mul_assoc]

lemma move_inj (s : Lamp A) : Injective (move (m := m) s) :=
  (show LeftInverse (move s⁻¹) (move (m := m) s) from fun x => by
    rw [← move_mul, inv_mul_cancel, move_one]).injective

def push (x : X m) (u : Ray m) : Ray m
  | 0 => x
  | n + 1 => u n

def rest (u : Ray m) : Ray m := fun n => u (n + 1)

@[simp] lemma push_zero (x : X m) (u : Ray m) : push x u 0 = x := rfl
@[simp] lemma push_succ (x : X m) (u : Ray m) (n) : push x u (n + 1) = u n := rfl
@[simp] lemma rest_push (x : X m) (u : Ray m) : rest (push x u) = u := rfl
@[simp] lemma push_rest (u : Ray m) : push (u 0) (rest u) = u := by
  funext n; cases n <;> rfl

lemma push_inj (x : X m) : Injective (push x) := (show LeftInverse rest (push x) from
  fun _ => rfl).injective

/- A permutation at every vertex, represented by the largest closed recursion. -/
def Step (S : Set (Perm (Ray m))) (g : Perm (Ray m)) : Prop :=
  ∃ (s : Lamp A) (f : X m → Perm (Ray m)), (∀ x, f x ∈ S) ∧
    ∀ x u, g (push x u) = push (move s x) (f x u)

def acts (g : Perm (Ray m)) : Prop :=
  ∃ S : Set (Perm (Ray m)), g ∈ S ∧ ∀ p ∈ S, Step S p

lemma unfold_acts {g : Perm (Ray m)} (h : acts g) : Step {p | acts p} g := by
  obtain ⟨S, hg, hS⟩ := h
  obtain ⟨s, f, hf, he⟩ := hS g hg
  exact ⟨s, f, fun x => ⟨S, hf x, hS⟩, he⟩

lemma fold_acts {g : Perm (Ray m)} (h : Step {p | acts p} g) : acts g := by
  refine ⟨insert g {p | acts p}, Set.mem_insert _ _, fun p hp => ?_⟩
  have ht : Step {p | acts p} p := by
    rcases hp with rfl | hp
    · exact h
    exact unfold_acts hp
  obtain ⟨s, f, hf, he⟩ := ht
  exact ⟨s, f, fun x => .inr (hf x), he⟩

variable (m)

def D : Subgroup (Perm (Ray m)) where
  carrier := {g | acts g}
  one_mem' := by
    refine ⟨{1}, rfl, ?_⟩
    rintro _ rfl
    exact ⟨1, fun _ => 1, fun _ => rfl, fun x u => by simp [move_one]⟩
  mul_mem' := by
    intro g h hg hh
    let S : Set (Perm (Ray m)) := {p | ∃ a b, acts a ∧ acts b ∧ a * b = p}
    refine ⟨S, ⟨g, h, hg, hh, rfl⟩, ?_⟩
    rintro p ⟨a, b, ha, hb, rfl⟩
    obtain ⟨s, f, hf, he⟩ := unfold_acts ha
    obtain ⟨t, k, hk, hu⟩ := unfold_acts hb
    refine ⟨s * t, fun x => f (move t x) * k x, fun x => ⟨_, _, hf _, hk _, rfl⟩, ?_⟩
    intro x u
    rw [Perm.mul_apply, hu, he, move_mul, Perm.mul_apply]
  inv_mem' := by
    intro g hg
    let S : Set (Perm (Ray m)) := {p | ∃ a, acts a ∧ a⁻¹ = p}
    refine ⟨S, ⟨g, hg, rfl⟩, ?_⟩
    rintro p ⟨a, ha, rfl⟩
    obtain ⟨s, f, hf, he⟩ := unfold_acts ha
    refine ⟨s⁻¹, fun x => (f (move s⁻¹ x))⁻¹, fun x => ⟨_, hf _, rfl⟩, ?_⟩
    intro x u
    apply a.injective
    rw [he, ← move_mul, mul_inv_cancel, move_one]
    simp

variable {m}

lemma decomp (g : D m) : ∃ (s : Lamp A) (f : X m → D m),
    ∀ x u, g.val (push x u) = push (move s x) ((f x).val u) := by
  obtain ⟨s, f, hf, he⟩ := unfold_acts g.property
  exact ⟨s, fun x => ⟨f x, hf x⟩, he⟩

noncomputable def lamps (g : D m) := (decomp g).choose
noncomputable def sect (g : D m) := (decomp g).choose_spec.choose

lemma run (g : D m) (x : X m) (u : Ray m) :
    g.val (push x u) = push (move (lamps g) x) ((sect g x).val u) :=
  (decomp g).choose_spec.choose_spec x u

lemma ext (g h : D m) (he : ∀ x u, g.val (push x u) = h.val (push x u)) : g = h := by
  apply Subtype.ext
  apply Perm.ext
  intro u
  simpa using he (u 0) (rest u)

lemma root_unique (g : D m) (s : Lamp A) (f : X m → D m)
    (he : ∀ x u, g.val (push x u) = push (move s x) ((f x).val u)) : lamps g = s := by
  funext a
  let x : X m := ((.inl a, false), 1)
  have hh := congrFun ((run g x (fun _ => x)).symm.trans (he x (fun _ => x))) 0
  have ht := congrArg Prod.snd hh
  change lamps g a * 1 = s a * 1 at ht
  exact mul_right_cancel ht

variable (m)

noncomputable def root : D m →* Lamp A where
  toFun := lamps
  map_one' := root_unique _ 1 (fun _ => 1) (by intro x u; simp [move_one])
  map_mul' g h := root_unique _ (lamps g * lamps h)
    (fun x => sect g (move (lamps h) x) * sect h x) (by
      intro x u
      simp only [Subgroup.coe_mul, Perm.mul_apply, run, move_mul])

noncomputable def character (x : V A) : D m →* Bit :=
  (Pi.evalMonoidHom (fun _ : V A => Bit) x).comp (root m)

variable {m}

noncomputable def stitch (s : Lamp A) (f : X m → D m) : D m :=
  let p : Perm (Ray m) := {
    toFun := fun u => push (move s (u 0)) ((f (u 0)).val (rest u))
    invFun := fun v => push (move s⁻¹ (v 0)) ((f (move s⁻¹ (v 0))).val.symm (rest v))
    left_inv := by intro u; simp [← move_mul, move_one]
    right_inv := by intro u; simp [← move_mul, move_one] }
  ⟨p, fold_acts ⟨s, fun x => (f x).val, fun x => (f x).property, fun _ _ => rfl⟩⟩

lemma stitch_run (s : Lamp A) (f : X m → D m) (x) (u) :
    (stitch s f).val (push x u) = push (move s x) ((f x).val u) := rfl

lemma lamps_stitch (s : Lamp A) (f : X m → D m) : lamps (stitch s f) = s :=
  root_unique _ _ _ (stitch_run s f)

lemma full (m : Fin 3 → A) : Full (character m) := by
  intro s
  refine ⟨stitch s (fun _ => 1), fun a => ?_⟩
  exact congrFun (lamps_stitch s (fun _ : X m => 1)) a

noncomputable def key (i : Coord m) := (read m i).comp (root m)

lemma entries_eq (m : Fin 3 → A) : entries m (character m) = Set.range (key (m := m)) := by
  ext i
  constructor
  · rintro (⟨x, rfl⟩ | ⟨x, y, hy, rfl⟩)
    · exact ⟨(.inl x, false), rfl⟩
    · exact ⟨(.inr ⟨x, y, hy⟩, false), rfl⟩
  · rintro ⟨⟨(x | ⟨x, y, hy⟩), _⟩, rfl⟩
    · exact .inl ⟨x, rfl⟩
    · exact .inr ⟨x, y, hy, rfl⟩

lemma key_move (g : D m) (x : X m) : move (lamps g) x = x ↔ key x.1 g = 1 := by
  change (x.1, key x.1 g * x.2) = x ↔ _
  cases x
  simp

open Classical in
noncomputable def copy (x : X m) : D m →* D m where
  toFun g := stitch 1 (fun y => if y = x then g else 1)
  map_one' := by
    apply ext
    intro y u
    simp [stitch_run, move_one]
  map_mul' g h := by
    apply ext
    intro y u
    by_cases he : y = x <;> simp [stitch_run, move_one, he]

lemma copy_here (x : X m) (g : D m) (u) : (copy x g).val (push x u) = push x (g.val u) := by
  classical
  change (stitch 1 (fun y => if y = x then g else 1)).val _ = _
  simp [stitch_run, move_one]

lemma copy_away {x y : X m} (h : y ≠ x) (g : D m) (u) :
    (copy x g).val (push y u) = push y u := by
  classical
  change (stitch 1 (fun z => if z = x then g else 1)).val _ = _
  simp [stitch_run, move_one, h]

lemma copy_inj (x : X m) : Injective (copy x) := by
  intro a b he
  apply Subtype.ext
  apply Perm.ext
  intro u
  apply push_inj x
  rw [← copy_here, he, copy_here]

lemma copy_root (x : X m) (g : D m) : lamps (copy x g) = 1 := by
  classical
  exact lamps_stitch 1 (fun y => if y = x then g else 1)

lemma copy_comm {x y : X m} (h : x ≠ y) (a b : D m) : Commute (copy x a) (copy y b) := by
  apply ext
  intro z u
  simp only [Subgroup.coe_mul, Perm.mul_apply]
  by_cases hx : z = x
  · subst z; rw [copy_away h, copy_here, copy_away h]
  by_cases hy : z = y
  · subst z; rw [copy_away hx, copy_here, copy_away hx]
  rw [copy_away hx, copy_away hy, copy_away hx]

lemma copy_disjoint {x y : X m} (h : x ≠ y) {a b : D m} (he : copy x a = copy y b) : a = 1 := by
  apply Subtype.ext
  apply Perm.ext
  intro u
  apply push_inj x
  rw [← copy_here, he, copy_away h]
  rfl

lemma conj_copy (g : D m) (x : X m) (a : D m) :
    g * copy x a * g⁻¹ = copy (move (lamps g) x) (sect g x * a * (sect g x)⁻¹) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply ext
  intro y u
  simp only [Subgroup.coe_mul, Perm.mul_apply]
  by_cases he : y = x
  · subst y
    rw [copy_here, run, run, copy_here]
    simp
  · rw [copy_away he, run, copy_away ((move_inj (lamps g)).ne he)]

lemma moves_ne {g a : D m} {x : X m} (h : move (lamps g) x ≠ x) (ha : a ≠ 1) :
    ¬ Commute g (copy x a) := by
  intro hc
  apply ha
  apply copy_disjoint h.symm (b := sect g x * a * (sect g x)⁻¹)
  rw [← conj_copy, hc.eq, mul_inv_cancel_right]

lemma move_exists (m : Fin 3 → A) : ∃ (g : D m) (x : X m), move (lamps g) x ≠ x := by
  let x : X m := ((.inl (hub 1), false), 1)
  obtain ⟨g, hg⟩ := full m (fun _ => onBit)
  refine ⟨g, x, ?_⟩
  rw [ne_eq, key_move]
  change character m (hub 1) g ≠ 1
  rw [hg]
  exact on_ne

lemma disp_induct (P : D m → Prop)
    (first : ∀ g (x : X m), move (lamps g) x ≠ x → P g)
    (child : ∀ g x, move (lamps g) x = x → P (sect g x) → P g)
    (g : D m) (hg : g ≠ 1) : P g := by
  obtain ⟨u, n, h⟩ : ∃ u n, g.val u n ≠ u n := by
    by_contra! h
    exact hg (Subtype.ext (Perm.ext fun u => funext (h u)))
  clear hg
  induction n generalizing u g with
  | zero =>
    apply first g (u 0)
    intro he
    apply h
    have hrun := run g (u 0) (rest u)
    rw [push_rest, he] at hrun
    exact congrFun hrun 0
  | succ n ih =>
    by_cases he : move (lamps g) (u 0) = u 0
    · apply child _ _ he
      apply ih _ (rest u)
      intro hn
      apply h
      have hrun := run g (u 0) (rest u)
      rw [push_rest] at hrun
      rw [hrun, push_succ, hn]; rfl
    · exact first _ _ he

def Silent (g : D m) := ∀ χ : D m →* Bit, χ g = 1

lemma silent_comm (g h : D m) : Silent ⁅g, h⁆ := by
  intro χ
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]

lemma silent_copy {t : D m} (ht : Silent t) (x) : Silent (copy x t) := fun χ => ht (χ.comp (copy x))

lemma silent_ne (m : Fin 3 → A) : ∃ t : D m, Silent t ∧ t ≠ 1 := by
  obtain ⟨g, x, h⟩ := move_exists m
  have hg : g ≠ 1 := by intro he; subst g; exact h (by rw [key_move, map_one])
  exact ⟨_, silent_comm g (copy x g), mt commutatorElement_eq_one_iff_commute.mp (moves_ne h hg)⟩

lemma lift_noncomm {g a : D m} {x} (he : move (lamps g) x = x)
    (h : ¬ Commute (sect g x) a) : ¬ Commute g (copy x a) := by
  intro hc
  have ht := conj_copy g x a
  rw [hc.eq, mul_inv_cancel_right, he] at ht
  have hu := copy_inj x ht.symm
  rw [mul_inv_eq_iff_eq_mul] at hu
  exact h hu

lemma silent_disturb (g : D m) (h : g ≠ 1) : ∃ a, Silent a ∧ ¬ Commute g a := by
  apply disp_induct (fun z => ∃ a, Silent a ∧ ¬ Commute z a) _ _ g h
  · intro z x hx
    obtain ⟨t, ht, hn⟩ := silent_ne m
    exact ⟨_, silent_copy ht x, moves_ne hx hn⟩
  · rintro z x he ⟨a, ha, hc⟩
    exact ⟨_, silent_copy ha x, lift_noncomm he hc⟩

lemma silent_pair (m : Fin 3 → A) : ∃ a b : D m, Silent a ∧ Silent b ∧ ⁅a, b⁆ ≠ 1 := by
  obtain ⟨a, ha, hn⟩ := silent_ne m
  obtain ⟨b, hb, hc⟩ := silent_disturb a hn
  exact ⟨a, b, ha, hb, mt commutatorElement_eq_one_iff_commute.mp hc⟩

lemma test_copy (g : D m) (x : X m) (a b : D m) (ha : Silent a) (hb : Silent b)
    (hc : ¬ Commute g (copy x ⁅a, b⁆)) : TestAt g (key x.1) := by
  refine ⟨copy x a, copy x b, fun χ => ⟨silent_copy ha x χ, silent_copy hb x χ⟩,
    by rwa [← map_commutatorElement], ?_⟩
  intro z hz
  rw [← map_inv, conj_copy]
  exact copy_comm (mt (key_move z x).mp hz) _ _

lemma test_flip (i : Coord m) (g : D m) (hg : key i g ≠ 1) : TestAt g (key i) := by
  obtain ⟨a, b, ha, hb, hn⟩ := silent_pair m
  exact test_copy g (i, 1) a b ha hb (moves_ne (mt (key_move g (i, 1)).mp hg) hn)

lemma test_nontrivial (g : D m) (hg : g ≠ 1) : ∃ i : Coord m, TestAt g (key i) := by
  apply disp_induct (fun z => ∃ i : Coord m, TestAt z (key i)) _ _ g hg
  · intro z x hx
    exact ⟨x.1, test_flip _ _ (mt (key_move z x).mpr hx)⟩
  · rintro z x he ⟨_, a, b, h, hc, _⟩
    exact ⟨x.1, test_copy z x a b (fun χ => (h χ).1) (fun χ => (h χ).2) (lift_noncomm he hc)⟩

def outside (x : X m) : Subgroup (D m) where
  carrier := {g | ∀ u, g.val (push x u) = push x u}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro g h hg hh u
    rw [Subgroup.coe_mul, Perm.mul_apply, hh u, hg u]
  inv_mem' := by
    intro g hg u
    apply g.val.injective
    simp [hg u]

lemma outside_move (x : X m) (b : outside x) : move (lamps b.val) x = x := by
  have h : b.val.val (push x (fun _ => x)) = push x (fun _ => x) := b.property _
  rw [run] at h
  exact congrFun h 0

lemma outside_comm (x : X m) (b : outside x) (a : D m) : Commute b.val (copy x a) := by
  apply ext
  intro y u
  simp only [Subgroup.coe_mul, Perm.mul_apply]
  by_cases he : y = x
  · subst y; rw [copy_here, b.property, b.property, copy_here]
  have hn : move (lamps b.val) y ≠ x := by
    intro h
    exact he (move_inj _ (h.trans (outside_move x b).symm))
  rw [copy_away he, run, copy_away hn]

noncomputable def join (x : X m) : D m × outside x →* D m where
  toFun z := copy x z.1 * z.2.val
  map_one' := by simp
  map_mul' := by
    rintro ⟨g, b⟩ ⟨h, d⟩
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Subgroup.coe_mul, mul_assoc]
    rw [← mul_assoc b.val, (outside_comm x b h).eq, mul_assoc]

lemma join_injective (x : X m) : Injective (join x) := by
  rintro ⟨a, b⟩ ⟨d, e⟩ h
  change copy x a * b.val = copy x d * e.val at h
  have had : a = d := by
    apply Subtype.ext
    apply Perm.ext
    intro u
    have ht := congrArg (fun z : D m => z.val (push x u)) h
    simp only [Subgroup.coe_mul, Perm.mul_apply] at ht
    rw [b.property u, e.property u, copy_here, copy_here] at ht
    exact push_inj x ht
  subst d
  exact Prod.ext rfl (Subtype.ext (mul_left_cancel h))

lemma range_join (x : X m) (g) : (∃ z, join x z = g) ↔ key x.1 g = 1 := by
  constructor
  · rintro ⟨⟨a, b⟩, rfl⟩
    change key x.1 (copy x a * b.val) = 1
    have he : key x.1 (copy x a) = 1 := (key_move _ x).mp (by rw [copy_root, move_one])
    rw [map_mul, he, one_mul]
    exact (key_move _ x).mp (outside_move x b)
  · intro h
    have ht : (copy x (sect g x))⁻¹ * g ∈ outside x := by
      intro u
      rw [Subgroup.coe_mul, Perm.mul_apply, run, (key_move g x).mpr h, ← copy_here]
      simp
    exact ⟨(sect g x, ⟨_, ht⟩), mul_inv_cancel_left _ _⟩

lemma split_key (i : Coord m) : SplitChar (key i) := by
  let x : X m := (i, 1)
  let y : X m := (i, onBit)
  have hn : x ≠ y := fun h => on_ne (congrArg Prod.snd h.symm)
  obtain ⟨g, _, hg⟩ := silent_ne m
  have hc (z : X m) : copy z g ≠ 1 := fun h => hg (copy_inj z (h.trans (map_one _).symm))
  have ho : copy y g ∈ outside x := fun u => copy_away hn _ u
  refine ⟨D m, outside x, inferInstance, inferInstance, join x, range_join x,
    ⟨g, ?_⟩, ⟨copy y g, ho⟩, ?_⟩
  · change copy x g * 1 ≠ 1
    simpa using hc x
  · change copy x 1 * copy y g ≠ 1
    simpa using hc y

noncomputable def portrait (g : D m) : List (X m) → Lamp A
  | [] => lamps g
  | x :: w => portrait (sect g x) w

lemma portrait_inj (m : Fin 3 → A) : Injective (portrait (m := m)) := by
  intro g h he
  apply Subtype.ext
  apply Perm.ext
  intro u
  funext n
  induction n generalizing g h u with
  | zero =>
    have h0 : lamps g = lamps h := congrFun he []
    have had := run g (u 0) (rest u)
    have hbd := run h (u 0) (rest u)
    rw [push_rest] at had hbd
    rw [had, hbd, push_zero, push_zero, h0]
  | succ n ih =>
    have had := run g (u 0) (rest u)
    have hbd := run h (u 0) (rest u)
    rw [push_rest] at had hbd
    rw [had, hbd, push_succ, push_succ]
    exact ih (funext fun w => congrFun he (u 0 :: w)) _

abbrev Plan (m : Fin 3 → A) := List (X m) → Lamp A

def forward (p : Plan m) (u : Ray m) : Ray m
  | 0 => move (p []) (u 0)
  | n + 1 => forward (fun w => p (u 0 :: w)) (rest u) n

def backward (p : Plan m) (u : Ray m) : Ray m
  | 0 => move (p [])⁻¹ (u 0)
  | n + 1 => backward (fun w => p (move (p [])⁻¹ (u 0) :: w)) (rest u) n

lemma forward_push (p : Plan m) (x : X m) (u) : forward p (push x u) =
    push (move (p []) x) (forward (fun w => p (x :: w)) u) := by
  funext n; cases n <;> rfl

def applyPlan (p : Plan m) : Perm (Ray m) where
  toFun := forward p
  invFun := backward p
  left_inv := by
    intro u
    funext n
    induction n generalizing p u with
    | zero => simp [forward, backward, ← move_mul, move_one]
    | succ n ih =>
      rw [backward, forward, ← move_mul, inv_mul_cancel, move_one]
      exact ih (fun w => p (u 0 :: w)) (rest u)
  right_inv := by
    intro u
    funext n
    induction n generalizing p u with
    | zero => simp [forward, backward, ← move_mul, move_one]
    | succ n ih =>
      rw [forward, backward]
      exact ih (fun w => p (move (p [])⁻¹ (u 0) :: w)) (rest u)

def build (p : Plan m) : D m := by
  refine ⟨applyPlan p, Set.range (applyPlan (m := m)), Set.mem_range_self p, ?_⟩
  rintro _ ⟨q, rfl⟩
  exact ⟨q [], fun x => applyPlan (fun w => q (x :: w)), fun _ => Set.mem_range_self _,
    forward_push q⟩

lemma portrait_build (p : Plan m) : portrait (build p) = p := by
  funext w
  induction w generalizing p with
  | nil =>
    exact root_unique (build p) (p []) (fun x => build (fun w => p (x :: w))) (forward_push p)
  | cons x w ih =>
    have he : sect (build p) x = build (fun w => p (x :: w)) := by
      apply Subtype.ext
      apply Perm.ext
      intro u
      exact congrArg rest ((run (build p) x u).symm.trans (forward_push p x u))
    rw [portrait, he, ih]

local instance bitTopology : TopologicalSpace Bit := ⊥
local instance bitDiscrete : DiscreteTopology Bit := ⟨rfl⟩
local instance bitFinite : Finite Bit := inferInstanceAs (Finite (Fin 2))

noncomputable local instance treeTopology (m : Fin 3 → A) : TopologicalSpace (D m) :=
  TopologicalSpace.induced portrait inferInstance

noncomputable def portraitHomeo (m : Fin 3 → A) : D m ≃ₜ Plan m :=
  (Equiv.ofBijective portrait ⟨portrait_inj m, fun p => ⟨build p, portrait_build p⟩⟩)
    |>.toHomeomorphOfIsInducing (Topology.IsInducing.induced _)

local instance treeCompact (m : Fin 3 → A) : CompactSpace (D m) :=
  (portraitHomeo m).symm.compactSpace

local instance treeT2 (m : Fin 3 → A) : T2Space (D m) := (portraitHomeo m).symm.t2Space

local instance treeTD (m : Fin 3 → A) : TotallyDisconnectedSpace (D m) :=
  (portraitHomeo m).symm.totallyDisconnectedSpace

lemma portrait_continuous (m : Fin 3 → A) : Continuous (portrait (m := m)) := continuous_induced_dom

lemma root_continuous (m : Fin 3 → A) : Continuous (lamps (m := m)) :=
  (continuous_apply []).comp (portrait_continuous m)

lemma sect_continuous (x : X m) : Continuous (fun g : D m => sect g x) := by
  apply continuous_induced_rng.mpr
  exact continuous_pi fun w => (continuous_apply (x :: w)).comp (portrait_continuous m)

lemma key_continuous (i : Coord m) : Continuous (key i) := by
  rcases i with ⟨x | ⟨x, y⟩, k⟩
  · exact (continuous_apply x).comp (root_continuous m)
  · exact ((continuous_apply x).comp (root_continuous m)).mul
      ((continuous_apply y.val).comp (root_continuous m))

lemma sect_copy_away {x y : X m} (h : y ≠ x) (g : D m) : sect (copy x g) y = 1 := by
  apply Subtype.ext
  apply Perm.ext
  intro u
  exact congrArg rest ((run (copy x g) y u).symm.trans (copy_away h g u))

lemma sect_one (x : X m) : sect 1 x = 1 := by
  apply Subtype.ext
  apply Perm.ext
  intro u
  exact congrArg rest (run 1 x u).symm

open Filter Topology

lemma copies_vanish (f : X m → D m) : Tendsto (fun x => copy x (f x)) cofinite (𝓝 1) := by
  rw [nhds_induced portrait, tendsto_comap_iff, tendsto_pi_nhds]
  intro w
  apply tendsto_const_nhds.congr'
  cases w with
  | nil =>
    apply Eventually.of_forall
    intro x
    change lamps (1 : D m) = lamps (copy x (f x))
    rw [copy_root]; exact map_one (root m)
  | cons y w =>
    filter_upwards [eventually_cofinite_ne y] with x hx
    change portrait 1 (y :: w) = portrait (copy x (f x)) (y :: w)
    rw [portrait, portrait, sect_one, sect_copy_away (Ne.symm hx)]

lemma factor_inter [IsTopologicalGroup G] {B : Type} [Group B]
    (f : K × B →* G) (hf : Injective f) (hc : IsCompact (Set.range f))
    (ho : IsOpen (Set.range f)) (U : OpenSubgroup G) (h : ∀ k, f (k, 1) ∈ U) :
    Factor K (U : Subgroup G) := by
  let J := (U : Subgroup G).comap (f.comp (MonoidHom.inr K B))
  have hmem (k : K) (b : J) : f (k, b.val) ∈ U := by
    have h' : f (1, b.val) ∈ U := b.property
    simpa only [← map_mul, Prod.mk_mul_mk, mul_one, one_mul, OpenSubgroup.mem_toSubgroup] using
      U.mul_mem (h k) h'
  let r : K × J →* (U : Subgroup G) := {
    toFun := fun z => ⟨f (z.1, z.2.val), hmem _ _⟩
    map_one' := Subtype.ext (map_one f)
    map_mul' := fun x y => Subtype.ext (map_mul f (x.1, x.2.val) (y.1, y.2.val)) }
  have hinj : Injective r := by
    intro x y he
    have eq : (x.1, x.2.val) = (y.1, y.2.val) := hf (congrArg Subtype.val he)
    exact Prod.ext (Prod.mk.inj eq).1 (Subtype.ext (Prod.mk.inj eq).2)
  have hr : Set.range r = ((U : Subgroup G).subtype) ⁻¹' Set.range f := by
    ext z
    constructor
    · rintro ⟨⟨a, b⟩, rfl⟩
      exact ⟨(a, b.val), rfl⟩
    · rintro ⟨⟨a, b⟩, he⟩
      have hu : f (a, b) ∈ U := he.symm ▸ z.property
      have hb : b ∈ J := by
        change f (1, b) ∈ U
        simpa only [← map_inv, ← map_mul, Prod.inv_mk, Prod.mk_mul_mk, inv_one, one_mul,
          inv_mul_cancel, OpenSubgroup.mem_toSubgroup] using U.mul_mem (U.inv_mem (h a)) hu
      exact ⟨(a, ⟨b, hb⟩), Subtype.ext he⟩
  refine ⟨J, inferInstance, r, hinj, ?_⟩
  rw [hr]
  have hclosed := U.isClosed.isClosedEmbedding_subtypeVal
  exact ⟨hclosed.isCompact_preimage hc, ho.preimage continuous_subtype_val⟩

variable [Infinite A] in
lemma letters_infinite (m : Fin 3 → A) : Infinite (X m) := by
  apply Infinite.of_injective (fun a : A => (((Sum.inl (hub a), false), 1) : X m))
  intro a b he
  simpa using he

lemma recurs_of_open [Infinite A] [IsTopologicalGroup G] [CompactSpace H]
    (j : D m × H →* G) (hj : Injective j) (hc : Continuous j) (ho : IsOpenMap j) :
    Recurs (D m) G := by
  intro U
  have : Infinite (X m) := letters_infinite m
  obtain ⟨x, hx⟩ : ∃ x : X m, ∀ g, j (copy x g, 1) ∈ U := by
    by_contra! h
    choose f hf using h
    have ht : Tendsto (fun y => j (copy y (f y), 1)) cofinite (𝓝 1) := by
      have hj' := (hc.tendsto (1, 1)).comp ((copies_vanish f).prodMk_nhds tendsto_const_nhds)
      simpa only [Function.comp_def, show j (1, 1) = 1 from map_one j] using hj'
    obtain ⟨y, hy⟩ := (ht.eventually (U.isOpen.eventually_mem U.one_mem)).exists
    exact hf y hy
  let p : D m × (outside x × H) →* D m × H :=
    ((join x).prodMap (MonoidHom.id H)).comp MulEquiv.prodAssoc.symm.toMonoidHom
  have hp : Injective p := by
    rintro ⟨a, b, c⟩ ⟨d, e, f⟩ he
    change (join x (a, b), c) = (join x (d, e), f) at he
    have he' := join_injective x (Prod.mk.inj he).1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he'
    rw [(Prod.mk.inj he).2]
  have hr : Set.range (j.comp p) = j '' {z | key x.1 z.1 = 1} := by
    ext z
    constructor
    · rintro ⟨⟨a, b, c⟩, rfl⟩
      exact ⟨(join x (a, b), c), (range_join x _).mp ⟨_, rfl⟩, rfl⟩
    · rintro ⟨⟨u, v⟩, hu, rfl⟩
      obtain ⟨⟨a, b⟩, rfl⟩ := (range_join x u).mpr hu
      exact ⟨(a, b, v), rfl⟩
  apply factor_inter (j.comp p) (hj.comp hp) _ _ U
  · intro a
    change j (copy x a * 1, 1) ∈ U
    rw [mul_one]
    exact hx a
  · rw [hr]
    exact (isClosed_eq ((key_continuous x.1).comp continuous_fst)
      continuous_const).isCompact.image hc
  · rw [hr]
    apply ho
    exact (isOpen_discrete ({1} : Set Bit)).preimage ((key_continuous x.1).comp continuous_fst)

/- The topology determined by a compact open chart. -/
namespace Chart

variable {Y : Type} [Group Y] [TopologicalSpace K]

def Near (j : K →* Y) (g : Y) : Prop :=
  Tendsto (fun x => g * x * g⁻¹) (map j (𝓝 1)) (map j (𝓝 1))

lemma Near.mul {j : K →* Y} {g h : Y} (hg : Near j g) (hh : Near j h) : Near j (g * h) := by
  unfold Near at *
  simpa only [Function.comp_def, mul_inv_rev, mul_assoc] using hg.comp hh

def good (j : K →* Y) : Subgroup Y where
  carrier := {g | Near j g ∧ Near j g⁻¹}
  one_mem' := by
    simp only [Set.mem_ofPred_eq, inv_one, and_self, Near, one_mul, mul_one]
    exact tendsto_id
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨ha.mul hb, by rw [mul_inv_rev]; exact hb'.mul ha'⟩
  inv_mem' := by rintro a ⟨ha, ha'⟩; exact ⟨ha', by rwa [inv_inv]⟩

lemma near_of_lift {j : K →* Y} {g : Y} (f : K → K) (hf : Tendsto f (𝓝 1) (𝓝 1))
    (he : ∀ᶠ k in 𝓝 1, g * j k = j (f k) * g) : Near j g := by
  rw [Near, tendsto_map'_iff]
  apply (tendsto_map.comp hf).congr'
  filter_upwards [he] with k hk
  simp [hk]

variable [IsTopologicalGroup K]

lemma good_self (j : K →* Y) (k) : j k ∈ good j := by
  have h (u : K) : Near j (j u) := by
    apply near_of_lift (fun v => u * v * u⁻¹)
    · simpa using! (continuous_const.mul continuous_id |>.mul continuous_const :
        Continuous (fun v : K => u * v * u⁻¹)).tendsto 1
    · exact Eventually.of_forall fun v => by simp
  exact ⟨h k, by rw [← map_inv]; apply h⟩

lemma open_topology (j : K →* Y) (hj : Injective j) [T2Space K]
    (hn : ∀ g, Near j g) :
    ∃ _ : TopologicalSpace Y, IsTopologicalGroup Y ∧ T2Space Y ∧ Continuous j ∧ IsOpenMap j := by
  let B : GroupFilterBasis Y := {
    sets := {u | u ∈ map j (𝓝 1)}
    nonempty := ⟨Set.univ, univ_mem⟩
    inter_sets := fun hx hy => ⟨_, inter_mem hx hy, Set.Subset.rfl⟩
    one' := by
      intro U hU
      have hx := mem_of_mem_nhds (show j ⁻¹' U ∈ 𝓝 1 from hU)
      change j 1 ∈ U at hx
      rwa [map_one] at hx
    mul' := by
      intro U hU
      obtain ⟨v, hv, hv'⟩ := exists_nhds_one_split (mem_map.mp hU)
      refine ⟨j '' v, image_mem_map hv, ?_⟩
      rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      change j a * j b ∈ U
      rw [← map_mul]; exact hv' a ha b hb
    inv' := by
      intro U hU
      have hv : Tendsto (fun k : K => k⁻¹) (𝓝 1) (𝓝 1) := by
        simpa using (continuous_inv.tendsto (1 : K))
      have hw : (fun k : K => k⁻¹) ⁻¹' (j ⁻¹' U) ∈ 𝓝 1 := hv (mem_map.mp hU)
      refine ⟨j '' _, image_mem_map hw, ?_⟩
      rintro _ ⟨a, ha, rfl⟩
      change (j a)⁻¹ ∈ U
      rw [← map_inv]; exact ha
    conj' := fun g _ hU => ⟨_, hn g hU, Set.Subset.rfl⟩ }
  let := B.topology
  have ht := B.isTopologicalGroup
  have he : 𝓝 (1 : Y) = map j (𝓝 1) := by
    rw [B.nhds_one_eq]
    ext U
    exact ⟨fun ⟨_, hv, h⟩ => mem_of_superset hv h, fun hu => ⟨U, hu, Set.Subset.rfl⟩⟩
  refine ⟨B.topology, ht, (B.t2Space_iff_sInter_subset rfl).mpr ?_,
    continuous_of_continuousAt_one j ?_, IsTopologicalGroup.isOpenMap_iff_nhds_one.mpr he.le⟩
  · intro g hg
    obtain ⟨k, rfl⟩ : g ∈ Set.range j := hg _ (range_mem_map)
    by_contra h
    have hk : (1 : K) ≠ k := fun e => h (by rw [← e, map_one]; rfl)
    have hv : ({k} : Set K)ᶜ ∈ 𝓝 1 := isClosed_singleton.isOpen_compl.mem_nhds hk
    exact (hj.mem_set_image.mp (hg _ (image_mem_map hv))) rfl
  · rw [ContinuousAt, map_one, he]
    exact tendsto_map

def words (s : Set Y) : ℕ → Set Y
  | 0 => insert 1 s
  | n + 1 => words s n ∪ (fun y => y⁻¹) '' words s n ∪ Set.image2 (· * ·) (words s n) (words s n)

lemma covers {s : Set Y} (h : Subgroup.closure s = ⊤) : (⋃ n, words s n) = Set.univ := by
  have mono : Monotone (words s) := monotone_nat_of_le_succ fun n _ ha => .inl (.inl ha)
  apply Set.eq_univ_of_forall
  intro y
  rw [Set.mem_iUnion]
  have hy : y ∈ Subgroup.closure s := h.symm ▸ Subgroup.mem_top _
  induction hy using Subgroup.closure_induction with
  | mem a ha => exact ⟨0, .inr ha⟩
  | one => exact ⟨0, .inl rfl⟩
  | mul a b _ _ ia ib =>
    obtain ⟨i, hi⟩ := ia
    obtain ⟨j, hj⟩ := ib
    exact ⟨max i j + 1, .inr ⟨a, mono (le_max_left _ _) hi, b, mono (le_max_right _ _) hj, rfl⟩⟩
  | inv a _ ia =>
    obtain ⟨i, hi⟩ := ia
    exact ⟨i + 1, .inl (.inr ⟨a, hi, rfl⟩)⟩

lemma cg_countable {s : Set Y} (h : Subgroup.closure s = ⊤) (hs : s.Countable) : Countable Y := by
  rw [← Set.countable_univ_iff, ← covers h]
  apply Set.countable_iUnion
  intro n
  induction n with
  | zero => exact hs.insert _
  | succ n ih => exact (ih.union (ih.image _)).union (ih.image2 ih _)

omit [IsTopologicalGroup K] in
lemma countable_base [TopologicalSpace Y] [IsTopologicalGroup Y] [SecondCountableTopology K]
    (j : K →* Y) (hj : Injective j) (hc : Continuous j) (ho : IsOpenMap j)
    (s : Set Y) (hs : IsCompact s) (hg : Subgroup.closure s = ⊤) : SecondCountableTopology Y := by
  have hw (n) : IsCompact (words s n) := by
    induction n with
    | zero => exact hs.insert _
    | succ n ih => exact (ih.union (ih.image continuous_inv)).union (ih.mul ih)
  have : SigmaCompactSpace Y := isSigmaCompact_univ_iff.mp ⟨words s, hw, covers hg⟩
  let f (y : Y) (k : K) := y * j k
  have hopen (y) : IsOpenMap (f y) := (isOpenMap_mul_left y).comp ho
  have hcov : Set.univ ⊆ ⋃ y, Set.range (f y) := fun y _ =>
    Set.mem_iUnion.mpr ⟨y, 1, by simp [f]⟩
  obtain ⟨r, hr, hr'⟩ := isLindelof_univ.elim_countable_subcover _
    (fun y => (hopen y).isOpen_range) hcov
  have : Countable r := Set.countable_coe_iff.mpr hr
  have (y : r) : SecondCountableTopology (Set.range (f y.val)) := by
    have he : Topology.IsOpenEmbedding (f y.val) :=
      .of_continuous_injective_isOpenMap (continuous_const.mul hc)
        (fun _ _ h => hj (mul_left_cancel h)) (hopen _)
    exact he.isEmbedding.toHomeomorph.symm.secondCountableTopology
  apply secondCountableTopology_of_countable_cover (fun y : r => (hopen y.val).isOpen_range)
  apply Set.eq_univ_of_forall
  intro z
  obtain ⟨y, hy, hz⟩ := Set.mem_iUnion₂.mp (hr' (Set.mem_univ z))
  exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hz⟩

omit [IsTopologicalGroup K] in
lemma disconnected [TopologicalSpace Y] [IsTopologicalGroup Y] [TotallyDisconnectedSpace K]
    (j : K →* Y) (hj : Injective j) (ho : IsOpenMap j) :
    TotallyDisconnectedSpace Y := by
  rw [totallyDisconnectedSpace_iff_connectedComponent_one]
  have hop : IsOpen (j.range : Set Y) := ho.isOpen_range
  have hcl : IsClopen (j.range : Set Y) := ⟨j.range.isClosed_of_isOpen hop, hop⟩
  have hs : connectedComponent (1 : Y) ⊆ Set.range j :=
    hcl.connectedComponent_subset j.range.one_mem
  have ht := isPreconnected_connectedComponent.preimage_of_isOpenMap hj ho hs
  apply Set.Subset.antisymm _ (Set.singleton_subset_iff.mpr mem_connectedComponent)
  intro y hy
  obtain ⟨x, rfl⟩ := hs hy
  have hx : x = 1 := ht.subsingleton (show j x ∈ connectedComponent 1 from hy)
    (show j 1 ∈ connectedComponent 1 by rw [map_one]; exact mem_connectedComponent)
  rw [hx, map_one]; rfl

end Chart

lemma sect_mul (g h : D m) (x : X m) :
    sect (g * h) x = sect g (move (lamps h) x) * sect h x := by
  apply Subtype.ext
  apply Perm.ext
  intro u
  have eq := run (g * h) x u
  rw [Subgroup.coe_mul, Perm.mul_apply, run, run] at eq
  exact congrArg rest eq.symm

lemma move_near (x : X m) (g : D m) :
    ∀ᶠ h in 𝓝 g, move (lamps h) x = move (lamps g) x := by
  have he := (key_continuous x.1).continuousAt (x := g)
  have hs : {key x.1 g} ∈ 𝓝 (key x.1 g) := (isOpen_discrete _).mem_nhds rfl
  filter_upwards [he.preimage_mem_nhds hs] with h hh
  change key x.1 h = key x.1 g at hh
  change (x.1, key x.1 h * x.2) = (x.1, key x.1 g * x.2)
  rw [hh]

local instance treeGroup (m : Fin 3 → A) : IsTopologicalGroup (D m) := by
  have hm : Continuous (fun z : D m × D m => z.1 * z.2) := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro w
    change Continuous (fun z : D m × D m => portrait (z.1 * z.2) w)
    induction w with
    | nil =>
      have he (g h : D m) : lamps (g * h) = lamps g * lamps h := map_mul (root m) g h
      simp only [portrait, he]
      exact ((root_continuous m).comp continuous_fst).mul ((root_continuous m).comp continuous_snd)
    | cons x w ih =>
      simp only [portrait, sect_mul]
      apply continuous_iff_continuousAt.mpr
      intro z
      let a := move (lamps z.2) x
      have hc := ih.comp (((sect_continuous a).comp continuous_fst).prodMk
        ((sect_continuous x).comp continuous_snd))
      apply (hc.continuousAt (x := z)).congr_of_eventuallyEq
      filter_upwards [continuous_snd.continuousAt (x := z) (move_near x z.2)] with y hy
      change move (lamps y.2) x = a at hy
      rw [hy]; rfl
  refine { continuous_mul := hm, continuous_inv := ?_ }
  rw [continuous_iff_isClosed]
  intro s hs
  let T := {z : D m × D m | z.1 * z.2 = 1} ∩ Prod.snd ⁻¹' s
  have ht : IsClosed T := (isClosed_eq hm continuous_const).inter (hs.preimage continuous_snd)
  have he : (fun x : D m => x⁻¹) ⁻¹' s = Prod.fst '' T := by
    ext x
    constructor
    · intro h; exact ⟨(x, x⁻¹), ⟨mul_inv_cancel x, h⟩, rfl⟩
    · rintro ⟨⟨z, y⟩, ⟨h, hy⟩, rfl⟩
      change z * y = 1 at h
      change z⁻¹ ∈ s
      rw [inv_eq_of_mul_eq_one_right h]
      exact hy
  rw [he]
  exact (ht.isCompact.image continuous_fst).isClosed

deriving instance Countable for V

lemma treeSecond (hm : Subgroup.closure (Set.range m) = ⊤) : SecondCountableTopology (D m) := by
  have : Countable A := Chart.cg_countable hm (Set.countable_range m)
  exact (portraitHomeo m).secondCountableTopology

local instance treeInfinite [Infinite A] (m : Fin 3 → A) : Infinite (D m) := by
  have : Infinite (X m) := letters_infinite m
  obtain ⟨g, _, hg⟩ := silent_ne m
  apply Infinite.of_injective (fun x => copy x g)
  intro x y he
  by_contra hn
  exact hg (copy_disjoint hn he)

lemma sect_stitch (s : Lamp A) (f : X m → D m) (x) : sect (stitch s f) x = f x := by
  apply Subtype.ext
  apply Perm.ext
  intro u
  exact congrArg rest ((run (stitch s f) x u).symm.trans (stitch_run s f x u))

lemma stitch_cont {Y : Type} [TopologicalSpace Y] {s : Y → Lamp A} {f : Y → X m → D m}
    (hs : Continuous s) (hf : ∀ x, Continuous (fun y => f y x)) :
    Continuous (fun y => stitch (s y) (f y)) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro w
  change Continuous (fun y => portrait (stitch (s y) (f y)) w)
  cases w with
  | nil => simpa only [portrait, lamps_stitch]
  | cons x w =>
    simp only [portrait, sect_stitch]
    exact (continuous_apply w).comp ((portrait_continuous m).comp (hf x))

lemma stitch_identity : stitch (1 : Lamp A) (fun _ : X m => 1) = 1 := by
  apply ext
  intro x u
  simp [stitch_run, move_one]

/- Left translations of the marked graph and of the tree alphabet. -/
def turn (a : A) : V A → V A
  | hub b => hub (a * b)
  | p b k => p (a * b) k
  | q b k => q (a * b) k
  | r b k => r (a * b) k
  | lp b k i => lp (a * b) k i
  | lq b k i => lq (a * b) k i
  | lr b k i => lr (a * b) k i

lemma turn_one (x : V A) : turn 1 x = x := by cases x <;> simp [turn]

lemma turn_mul (a b : A) (x) : turn (a * b) x = turn a (turn b x) := by
  cases x <;> simp [turn, mul_assoc]

lemma turn_edge (a : A) {x y} (hy : y ∈ N m x) : turn a y ∈ N m (turn a x) := by
  cases x <;> simp only [N, Set.mem_union, Set.mem_range, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hy
  · rcases hy with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> simp [N, turn, mul_assoc]
  · rcases hy with rfl | rfl | ⟨_, rfl⟩ <;> simp [N, turn]
  · rcases hy with rfl | rfl | ⟨_, rfl⟩ <;> simp [N, turn]
  · rcases hy with rfl | rfl | ⟨_, rfl⟩ <;> simp [N, turn, mul_assoc]
  all_goals subst y; simp [N, turn]

def rot (a : A) : X m → X m
  | ((.inl x, c), b) => ((.inl (turn a x), c), b)
  | ((.inr ⟨x, y⟩, c), b) => ((.inr ⟨turn a x, turn a y, turn_edge a y.property⟩, c), b)

lemma edge_ext {x x' : V A} {y : {y // y ∈ N m x}} {y' : {y // y ∈ N m x'}}
    (hx : x = x') (hy : y.val = y'.val) :
    (⟨x, y⟩ : Σ z, {w // w ∈ N m z}) = ⟨x', y'⟩ := by
  subst x'; rw [show y = y' from Subtype.ext hy]

lemma rot_one (x : X m) : rot 1 x = x := by
  rcases x with ⟨⟨x | ⟨x, y⟩, c⟩, b⟩
  · simp [rot, turn_one]
  simp only [rot, Prod.mk.injEq, Sum.inr.injEq, and_true]
  exact edge_ext (turn_one _) (turn_one _)

lemma rot_mul (a b : A) (x : X m) : rot (a * b) x = rot a (rot b x) := by
  rcases x with ⟨⟨x | ⟨x, y⟩, c⟩, d⟩
  · simp [rot, turn_mul]
  simp only [rot, Prod.mk.injEq, Sum.inr.injEq, and_true]
  exact edge_ext (turn_mul _ _ _) (turn_mul _ _ _)

lemma rot_move (a : A) (s : Lamp A) (x : X m) :
    rot a (move s x) = move (s ∘ turn a⁻¹) (rot a x) := by
  rcases x with ⟨⟨x | ⟨x, y⟩, c⟩, b⟩ <;>
    simp [move, rot, read, ← turn_mul, turn_one]

lemma representatives (m : Fin 3 → A) :
    ∃ R : Set (X m), R.Finite ∧ ∀ x, ∃ a, rot a x ∈ R := by
  let U : Set (V A) := {hub 1} ∪ Set.range (p 1) ∪ Set.range (q 1) ∪ Set.range (r 1) ∪
    (⋃ k, Set.range (lp 1 k)) ∪ (⋃ k, Set.range (lq 1 k)) ∪ (⋃ k, Set.range (lr 1 k))
  have hU : U.Finite := by simp [U, Set.finite_range, Set.finite_iUnion]
  have hv (x : V A) : ∃ a, turn a x ∈ U := by
    cases x with
    | hub b | p b _ | q b _ | r b _ | lp b _ _ | lq b _ _ | lr b _ _ =>
      refine ⟨b⁻¹, ?_⟩
      simp [turn, U]
  let W (x : V A) : Set (V A ⊕ (Σ z : V A, {y // y ∈ N m z})) :=
    insert (.inl x) (Set.range (fun y : {y // y ∈ N m x} => Sum.inr ⟨x, y⟩))
  have hw (x) : (W x).Finite := by
    have := (finite_N m x).to_subtype
    exact (Set.finite_range _).insert _
  refine ⟨((⋃ x ∈ U, W x) ×ˢ Set.univ) ×ˢ Set.univ,
    ((hU.biUnion (fun x _ => hw x)).prod (Set.finite_univ)).prod Set.finite_univ, ?_⟩
  rintro ⟨⟨x | ⟨x, y⟩, c⟩, b⟩
  · obtain ⟨a, ha⟩ := hv x
    exact ⟨a, ⟨Set.mem_iUnion₂.mpr ⟨_, ha, .inl rfl⟩, trivial⟩, trivial⟩
  · obtain ⟨a, ha⟩ := hv x
    exact ⟨a, ⟨Set.mem_iUnion₂.mpr ⟨_, ha, .inr ⟨⟨_, turn_edge a y.property⟩, rfl⟩⟩,
      trivial⟩, trivial⟩

def rotRay (a : A) : Perm (Ray m) where
  toFun u := push (rot a (u 0)) (rest u)
  invFun u := push (rot a⁻¹ (u 0)) (rest u)
  left_inv := by intro u; simp [← rot_mul, rot_one]
  right_inv := by intro u; simp [← rot_mul, rot_one]

lemma rotRay_run (a : A) (x : X m) (u) : rotRay a (push x u) = push (rot a x) u := rfl

noncomputable def turnTree (a : A) (g : D m) :=
  stitch (lamps g ∘ turn a⁻¹) (fun x => sect g (rot a⁻¹ x))

lemma turnTree_cont (a : A) : Continuous (turnTree (m := m) a) := by
  apply stitch_cont
  · exact continuous_pi fun x => (continuous_apply _).comp (root_continuous m)
  · exact fun x => sect_continuous _

lemma turnTree_one (a : A) : turnTree a (1 : D m) = 1 := by
  have he : lamps (1 : D m) = 1 := map_one (root m)
  simp only [turnTree, he, sect_one]
  exact stitch_identity

lemma turnTree_run (a : A) (g : D m) (u) :
    rotRay a (g.val u) = (turnTree a g).val (rotRay a u) := by
  rw [← push_rest u, run, rotRay_run, rotRay_run, turnTree, stitch_run, rot_move,
    ← rot_mul, inv_mul_cancel, rot_one]

/- The forest and its prefix relations. -/
abbrev I := Fin 10
abbrev Space (m : Fin 3 → A) := I × Ray m
abbrev F (m : Fin 3 → A) := Perm (Space m)
abbrev Forest (m : Fin 3 → A) := I → D m

def em (m : Fin 3 → A) : Forest m →* F m where
  toFun k := {
    toFun := fun z => (z.1, (k z.1).val z.2)
    invFun := fun z => (z.1, (k z.1).val.symm z.2)
    left_inv := by intro z; simp
    right_inv := by intro z; simp }
  map_one' := rfl
  map_mul' _ _ := rfl

lemma em_inj (m : Fin 3 → A) : Injective (em m) := by
  intro a b h
  funext i
  apply Subtype.ext
  apply Perm.ext
  intro u
  exact congrArg Prod.snd (DFunLike.congr_fun h (i, u))

def RelNormal (G N : Subgroup (F m)) : Prop :=
  ∀ g ∈ G, ∀ n ∈ N, g * n * g⁻¹ ∈ N

def Match (n : ℕ) (u v : Ray m) : Prop := ∀ k < n, u k = v k

def Close (n : ℕ) (z w : Space m) : Prop := z.1 = w.1 ∧ Match n z.2 w.2

lemma Match.mono {n t : ℕ} {u v : Ray m} (h : Match n u v) (ht : t ≤ n) : Match t u v :=
  fun k hk => h k (hk.trans_le ht)

lemma Match.rest {u v : Ray m} {n} (h : Match (n + 1) u v) : Match n (rest u) (rest v) :=
  fun k hk => h (k + 1) (Nat.succ_lt_succ hk)

lemma Match.push {u v : Ray m} {n} (h : Match n u v) (x : X m) :
    Match (n + 1) (push x u) (push x v) := by
  intro k hk
  cases k with
  | zero => rfl
  | succ k => exact h k (Nat.lt_of_succ_lt_succ hk)

def Mild (g : F m) := ∀ n, ∃ t, ∀ z w, Close t z w → Close n (g z) (g w)

lemma Mild.mul {g h : F m} (hg : Mild g) (hh : Mild h) : Mild (g * h) := by
  intro n
  obtain ⟨t, ht⟩ := hg n
  obtain ⟨s, hs⟩ := hh t
  exact ⟨s, fun z w hzw => ht _ _ (hs z w hzw)⟩

def tame (m : Fin 3 → A) : Subgroup (F m) where
  carrier := {g | Mild g ∧ Mild g⁻¹}
  one_mem' := by
    have h : Mild (1 : F m) := fun n => ⟨n, fun _ _ h => h⟩
    exact ⟨h, by rwa [inv_one]⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨ha.mul hb, by rw [mul_inv_rev]; exact hb'.mul ha'⟩
  inv_mem' := by rintro a ⟨ha, ha'⟩; exact ⟨ha', by rwa [inv_inv]⟩

lemma tree_match (g : D m) {n} {u v} (h : Match n u v) : Match n (g.val u) (g.val v) := by
  induction n generalizing g u v with
  | zero => exact fun k hk => (Nat.not_lt_zero k hk).elim
  | succ n ih =>
    have he := h 0 (Nat.zero_lt_succ n)
    rw [← push_rest u, ← push_rest v, run, run, he]
    exact (ih _ h.rest).push _

lemma tame_em (k : Forest m) : em m k ∈ tame m := by
  have h (l : Forest m) : Mild (em m l) := by
    intro n
    refine ⟨n, ?_⟩
    rintro ⟨i, u⟩ ⟨j, v⟩ ⟨(he : i = j), hh⟩
    subst j
    exact ⟨rfl, tree_match (l i) hh⟩
  exact ⟨h k, by rw [← map_inv]; apply h⟩

def shuffle (m : Fin 3 → A) : Perm I →* F m where
  toFun e := e.prodCongr (Equiv.refl _)
  map_one' := rfl
  map_mul' _ _ := rfl

lemma shuffle_run (e : Perm I) (i) (u) : shuffle m e (i, u) = (e i, u) := rfl

lemma good_shuffle (e : Perm I) : shuffle m e ∈ Chart.good (em m) := by
  have h (d : Perm I) : Chart.Near (em m) (shuffle m d) := by
    apply Chart.near_of_lift (fun k i => k (d.symm i))
    · exact (continuous_pi fun i => continuous_apply (d.symm i)).tendsto 1
    · apply Eventually.of_forall
      intro k
      apply Perm.ext
      rintro ⟨i, u⟩
      change (d i, (k i).val u) = (d i, (k (d.symm (d i))).val u)
      rw [d.symm_apply_apply]
  exact ⟨h e, by rw [← map_inv]; apply h⟩

lemma tame_shuffle (e : Perm I) : shuffle m e ∈ tame m := by
  have h (d : Perm I) : Mild (shuffle m d) := fun n => ⟨n, fun _ _ hz => ⟨congrArg d hz.1, hz.2⟩⟩
  exact ⟨h e, by rw [← map_inv]; apply h⟩

def spin (i : I) (a : A) : F m where
  toFun z := (z.1, if z.1 = i then rotRay a z.2 else z.2)
  invFun z := (z.1, if z.1 = i then (rotRay a).symm z.2 else z.2)
  left_inv := by rintro ⟨j, u⟩; by_cases h : j = i <;> simp [h]
  right_inv := by rintro ⟨j, u⟩; by_cases h : j = i <;> simp [h]

lemma spin_run (i j : I) (a : A) (u) :
    spin (m := m) i a (j, u) = (j, if j = i then rotRay a u else u) := rfl

lemma spin_inv (i : I) (a : A) : (spin (m := m) i a)⁻¹ = spin i a⁻¹ := by
  apply Perm.ext
  rintro ⟨j, u⟩
  change (j, if j = i then (rotRay a).symm u else u) = _
  rw [spin_run]
  by_cases e : j = i <;> simp only [e, ite_true, ite_false]; rfl

lemma good_spin (i : I) (a : A) : spin i a ∈ Chart.good (em m) := by
  have h (b : A) : Chart.Near (em m) (spin i b) := by
    let f := fun (k : Forest m) (j : I) => if j = i then turnTree b (k j) else k j
    have hf : Continuous f := by
      apply continuous_pi
      intro j
      by_cases he : j = i
      · simp only [f, ite_eq_left he]; exact (turnTree_cont b).comp (continuous_apply j)
      simp only [f, ite_eq_right he]; exact continuous_apply j
    have ho : f 1 = 1 := by funext j; simp [f, turnTree_one]
    apply Chart.near_of_lift f (by simpa only [ho] using hf.tendsto 1)
    apply Eventually.of_forall
    intro k
    apply Perm.ext
    rintro ⟨j, u⟩
    change (j, if j = i then rotRay b ((k j).val u) else (k j).val u) =
      (j, (f k j).val (if j = i then rotRay b u else u))
    by_cases e : j = i <;> simp [f, e, turnTree_run]
  exact ⟨h a, by rw [spin_inv]; apply h⟩

lemma tame_spin (i : I) (a : A) : spin i a ∈ tame m := by
  have h (b : A) : Mild (spin (m := m) i b) := by
    intro n
    refine ⟨n + 1, ?_⟩
    rintro ⟨j, u⟩ ⟨l, v⟩ ⟨(he : j = l), (hh : Match _ u v)⟩
    subst l
    rw [spin_run, spin_run]
    by_cases hj : j = i
    · rw [ite_eq_left hj, ite_eq_left hj]
      refine ⟨rfl, ?_⟩
      change Match n (push (rot b (u 0)) (rest u)) (push (rot b (v 0)) (rest v))
      rw [hh 0 (Nat.zero_lt_succ _)]
      exact (hh.rest.push _).mono (Nat.le_succ n)
    · rw [ite_eq_right hj, ite_eq_right hj]
      exact ⟨rfl, hh.mono (Nat.le_succ n)⟩
  exact ⟨h a, by rw [spin_inv]; apply h⟩

variable {i j k l : I}

open Classical in
noncomputable def exchangeFn (i j : I) (x : X m) (z : Space m) : Space m :=
  if z.1 = i then (j, push x z.2) else if z.1 = j ∧ z.2 0 = x then (i, rest z.2) else z

lemma exchangeFn_i (i j : I) (x : X m) (u) : exchangeFn i j x (i, u) = (j, push x u) := by
  simp [exchangeFn]

lemma exchangeFn_j (h : i ≠ j) (x : X m) (u) : exchangeFn i j x (j, push x u) = (i, u) := by
  simp [exchangeFn, h.symm]

lemma exchangeFn_away {u : Ray m} {x : X m} (hi : k ≠ i) (hj : k ≠ j ∨ u 0 ≠ x) :
    exchangeFn (m := m) i j x (k, u) = (k, u) := by
  rcases hj with h | h <;> simp [exchangeFn, hi, h]

lemma exchangeFn_inv (h : i ≠ j) (x : X m) : Involutive (exchangeFn i j x) := by
  rintro ⟨k, u⟩
  by_cases hk : k = i
  · subst k; rw [exchangeFn_i, exchangeFn_j h]
  by_cases he : k = j ∧ u 0 = x
  · obtain ⟨rfl, rfl⟩ := he
    rw [← push_rest u]
    simp only [push_zero, exchangeFn_j h, exchangeFn_i]
  push Not at he
  have hf := exchangeFn_away (m := m) (x := x) (j := j) (u := u) hk (or_iff_not_imp_left.mpr
    (fun hk' => he (not_not.mp hk')))
  rw [hf, hf]

noncomputable def exchange (h : i ≠ j) (x : X m) : F m :=
  ⟨exchangeFn i j x, exchangeFn i j x, exchangeFn_inv h x, exchangeFn_inv h x⟩

lemma exchange_i (h : i ≠ j) (x : X m) (u) : exchange h x (i, u) = (j, push x u) :=
  exchangeFn_i i j x u

lemma exchange_j (h : i ≠ j) (x : X m) (u) : exchange h x (j, push x u) = (i, u) :=
  exchangeFn_j h x u

lemma exchange_away (h : i ≠ j) {u : Ray m} {x : X m} (hi : k ≠ i)
    (hj : k ≠ j ∨ u 0 ≠ x) : exchange h x (k, u) = (k, u) := exchangeFn_away hi hj

lemma tame_exchange (h : i ≠ j) (x : X m) : exchange h x ∈ tame m := by
  suffices Mild (exchange h x) from ⟨this, this⟩
  intro n
  refine ⟨n + 1, ?_⟩
  rintro ⟨k, u⟩ ⟨l, v⟩ ⟨(he : k = l), (hh : Match _ u v)⟩
  subst l
  by_cases hk : k = i
  · subst k; rw [exchange_i, exchange_i]
    exact ⟨rfl, (hh.push x).mono (by omega)⟩
  by_cases ha : k = j ∧ u 0 = x
  · obtain ⟨rfl, ha⟩ := ha
    have hb := (hh 0 (Nat.zero_lt_succ _)).symm.trans ha
    have hu : u = push x (rest u) := by rw [← ha, push_rest]
    have hv : v = push x (rest v) := by rw [← hb, push_rest]
    rw [hu, hv, exchange_j, exchange_j]
    exact ⟨rfl, hh.rest⟩
  have ht : k ≠ j ∨ u 0 ≠ x := not_and_or.mp ha
  rw [exchange_away h hk ht, exchange_away h hk (by rwa [← hh 0 (Nat.zero_lt_succ _)])]
  exact ⟨rfl, hh.mono (Nat.le_succ n)⟩

open Classical in
noncomputable def replaceTree (x : X m) (g t : D m) :=
  stitch (lamps g) fun y => if y = x then t else sect g y

lemma replace_here (x : X m) (g t : D m) (u) :
    (replaceTree x g t).val (push x u) = push (move (lamps g) x) (t.val u) := by
  simp [replaceTree, stitch_run]

lemma replace_away {x y : X m} (h : y ≠ x) (g t : D m) (u) :
    (replaceTree x g t).val (push y u) = g.val (push y u) := by
  simp [replaceTree, stitch_run, run g, h]

lemma replace_one (x : X m) : replaceTree x 1 1 = 1 := by
  have he : lamps (1 : D m) = 1 := map_one (root m)
  simp [replaceTree, he, sect_one, stitch_identity]

noncomputable def trade (i j : I) (x : X m) (f : Forest m) (k : I) : D m :=
  if k = i then sect (f j) x else if k = j then replaceTree x (f j) (f i) else f k

lemma trade_cont (i j : I) (x : X m) : Continuous (trade i j x) := by
  apply continuous_pi
  intro k
  by_cases hk : k = i
  · simp only [trade, ite_eq_left hk]; exact (sect_continuous x).comp (continuous_apply j)
  by_cases hl : k = j
  · simp only [trade, ite_eq_right hk, ite_eq_left hl, replaceTree]
    apply stitch_cont ((root_continuous m).comp (continuous_apply j))
    intro y
    by_cases he : y = x
    · simp only [ite_eq_left he]; exact continuous_apply i
    · simp only [ite_eq_right he]; exact (sect_continuous y).comp (continuous_apply j)
  simp only [trade, ite_eq_right hk, ite_eq_right hl]; exact continuous_apply k

lemma em_run (f : Forest m) (i) (u) : em m f (i, u) = (i, (f i).val u) := rfl

lemma good_exchange (h : i ≠ j) (x : X m) : exchange h x ∈ Chart.good (em m) := by
  suffices Chart.Near (em m) (exchange h x) from ⟨this, this⟩
  have ho : trade i j x 1 = 1 := by
    funext k
    simp [trade, sect_one, replace_one]
  apply Chart.near_of_lift (trade i j x) (by simpa only [ho] using (trade_cont i j x).tendsto 1)
  have hs : Tendsto (fun f : Forest m => f j) (𝓝 1) (𝓝 1) := (continuous_apply j).tendsto 1
  filter_upwards [hs (move_near x 1)] with f hf
  have he : move (lamps (f j)) x = x := by
    have ht : lamps (1 : D m) = 1 := map_one (root m)
    exact (show move (lamps (f j)) x = move (lamps 1) x from hf).trans (by rw [ht, move_one])
  apply Perm.ext
  rintro ⟨k, u⟩
  rw [Perm.mul_apply, Perm.mul_apply, em_run]
  by_cases hi : k = i
  · subst k; rw [exchange_i, exchange_i, em_run]
    simp only [trade, ite_eq_right h.symm, ite_true, replace_here, he]
  by_cases hj : k = j
  · subst k
    obtain ⟨y, v, rfl⟩ : ∃ y v, push y v = u := ⟨_, _, push_rest u⟩
    rw [run]
    by_cases hy : y = x
    · subst y
      rw [he, exchange_j, exchange_j, em_run]
      simp [trade]
    · have hn : move (lamps (f j)) y ≠ x := fun e => hy (move_inj _ (e.trans he.symm))
      rw [exchange_away h h.symm (.inr hn), exchange_away h h.symm (.inr hy), em_run]
      simp only [trade, ite_eq_right h.symm, ite_true, replace_away hy, run (f j)]
  rw [exchange_away h hi (.inl hj), exchange_away h hi (.inl hj), em_run]
  simp [trade, hi, hj]

/- Balanced permutations supported on four distinct roots. -/
structure Four (i j k l : I) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  il : i ≠ l
  jk : j ≠ k
  jl : j ≠ l
  kl : k ≠ l

def dbl (i j k l : I) : Perm I := swap i k * swap j l

lemma Four.first (q : Four i j k l) : dbl i j k l i = k := by
  rw [dbl, Perm.mul_apply, swap_apply_of_ne_of_ne q.ij q.il, swap_apply_left]

lemma Four.second (q : Four i j k l) : dbl i j k l j = l := by
  rw [dbl, Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne q.il.symm q.kl.symm]

lemma Four.transpose (q : Four i j k l) : Four i k j l :=
  ⟨q.ik, q.ij, q.il, q.jk.symm, q.kl, q.jl⟩

lemma spare {S : Finset I} (hS : S.card < 10) : ∃ i, i ∉ S := by
  by_contra! h
  have he : S = Finset.univ := Finset.eq_univ_of_forall h
  rw [he] at hS
  simp [I] at hS

lemma spares {S : Finset I} (hS : S.card ≤ 8) : ∃ k l, k ∉ S ∧ l ∉ S ∧ k ≠ l := by
  obtain ⟨k, hk⟩ := spare (S := S) (by omega)
  obtain ⟨l, hl⟩ := spare (S := insert k S) (by rw [Finset.card_insert_of_notMem hk]; omega)
  simp only [Finset.mem_insert, not_or] at hl
  exact ⟨k, l, hk, hl.2, (Ne.symm hl.1)⟩

lemma fresh (h : i ≠ j) : ∃ k l, Four i j k l := by
  obtain ⟨k, l, hk, hl, hkl⟩ := spares (S := {i, j}) (by
    have := Finset.card_insert_le i ({j} : Finset I); simp at this; omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk hl
  exact ⟨k, l, h, (Ne.symm hk.1), (Ne.symm hl.1), (Ne.symm hk.2), (Ne.symm hl.2), hkl⟩

def OnRoots (S : Finset I) (g : F m) : Prop := ∀ t, t ∉ S → ∀ u, g (t, u) = (t, u)

lemma OnRoots.inv {S : Finset I} {g : F m} (h : OnRoots S g) : OnRoots S g⁻¹ := by
  intro t ht u
  apply g.injective
  rw [h _ ht]; simp

lemma OnRoots.comm {S T : Finset I} {g b : F m} (hg : OnRoots S g) (hb : OnRoots T b)
    (h : ∀ t ∈ S, t ∉ T) : Commute g b := by
  apply Perm.Disjoint.commute
  rintro ⟨t, u⟩
  by_cases ht : t ∈ S
  · exact .inr (hb _ (h _ ht) _)
  exact .inl (hg _ ht _)

lemma dbl_on {S : Finset I} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hl : l ∈ S) :
    OnRoots S (shuffle m (dbl i j k l)) := by
  intro t ht u
  have hn (a : I) (ha : a ∈ S) : t ≠ a := fun he => ht (he.symm ▸ ha)
  rw [shuffle_run, dbl, Perm.mul_apply, swap_apply_of_ne_of_ne (hn j hj) (hn l hl),
    swap_apply_of_ne_of_ne (hn i hi) (hn k hk)]

lemma other_pair {b : F m} (q : Four i j k l) (hb : OnRoots {i, j} b) :
    OnRoots {k, l} (shuffle m (dbl i j k l) * b⁻¹ * (shuffle m (dbl i j k l))⁻¹) := by
  intro t ht u
  let d := dbl i j k l
  have he : d.symm t ∉ ({i, j} : Finset I) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht ⊢
    rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq]
    exact ⟨by rw [show d i = k from q.first]; exact ht.1,
      by rw [show d j = l from q.second]; exact ht.2⟩
  change (d (b⁻¹ (d.symm t, u)).1, (b⁻¹ (d.symm t, u)).2) = (t, u)
  rw [hb.inv _ he]; simp

lemma balance_run {b : F m} (q : Four i j k l) (hb : OnRoots {i, j} b)
    {t : I} (ht : t ≠ k) (ht' : t ≠ l) (u) :
    ⁅b, shuffle m (dbl i j k l)⁆ (t, u) = b (t, u) := by
  rw [commutatorElement_def, mul_assoc, mul_assoc, ← mul_assoc (shuffle m _), Perm.mul_apply,
    other_pair q hb t (by simp [ht, ht'])]

noncomputable def seeds (R : Set (X m)) (h : i ≠ j) : Set (F m) :=
  insert (shuffle m (swap i j)) (exchange h '' R ∪ Set.range (fun n => spin i (m n)))

variable {R : Set (X m)} {b : F m}

lemma seed_on (h : i ≠ j) (hb : b ∈ seeds R h) : OnRoots {i, j} b := by
  intro t ht u
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  rcases hb with rfl | (⟨x, _, rfl⟩ | ⟨n, rfl⟩)
  · rw [shuffle_run, swap_apply_of_ne_of_ne ht.1 ht.2]
  · exact exchange_away h ht.1 (.inl ht.2)
  · simp [spin_run, ht.1]

noncomputable def moves (R : Set (X m)) : Set (F m) :=
  ⋃ (i : I) (j : I) (k : I) (l : I) (q : Four i j k l),
    (fun b => ⁅b, shuffle m (dbl i j k l)⁆) '' seeds R q.ij

lemma mem_moves {g : F m} : g ∈ moves R ↔
    ∃ (i j k l : I) (q : Four i j k l) (b : F m), b ∈ seeds R q.ij ∧
      ⁅b, shuffle m (dbl i j k l)⁆ = g := by
  simp only [moves, Set.mem_iUnion, Set.mem_image]

lemma moves_finite (hr : R.Finite) : (moves R).Finite := by
  unfold moves
  apply Set.finite_iUnion; intro i
  apply Set.finite_iUnion; intro j
  apply Set.finite_iUnion; intro k
  apply Set.finite_iUnion; intro l
  apply Set.finite_iUnion; intro q
  have h : (seeds R q.ij).Finite := ((hr.image (exchange q.ij)).union
    (Set.finite_range (fun n => spin (m := m) i (m n)))).insert _
  exact h.image _

lemma moves_good (R : Set (X m)) : moves R ⊆ (Chart.good (em m) ⊓ tame m : Subgroup (F m)) := by
  intro g hg
  obtain ⟨i, j, k, l, q, b, hb, rfl⟩ := mem_moves.mp hg
  let J := Chart.good (em m) ⊓ tame m
  have h : b ∈ J := by
    rcases hb with rfl | (⟨x, _, rfl⟩ | ⟨n, rfl⟩)
    · exact ⟨good_shuffle _, tame_shuffle _⟩
    · exact ⟨good_exchange _ _, tame_exchange _ _⟩
    · exact ⟨good_spin _ _, tame_spin _ _⟩
  have hd : shuffle m (dbl i j k l) ∈ J := ⟨good_shuffle _, tame_shuffle _⟩
  exact J.mul_mem (J.mul_mem (J.mul_mem h hd) (J.inv_mem h)) (J.inv_mem hd)

variable {J : Subgroup (F m)}

lemma balanced (hs : moves R ⊆ J) (q : Four i j k l) (hb : b ∈ seeds R q.ij) :
    ⁅b, shuffle m (dbl i j k l)⁆ ∈ J := hs (mem_moves.mpr ⟨_, _, _, _, q, b, hb, rfl⟩)

lemma dbl_mem (hs : moves R ⊆ J) (q : Four i j k l) : shuffle m (dbl i j k l) ∈ J := by
  have h := balanced hs q.transpose (b := shuffle m (swap i k)) (.inl rfl)
  rw [commutatorElement_def, ← map_inv, swap_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul,
    mul_assoc (swap i k), mul_swap_eq_swap_mul, q.transpose.first, q.transpose.second,
    mul_assoc, mul_inv_cancel_right] at h
  exact h

lemma comm_ignore {Y : Type} [Group Y] (a b c : Y) (h : Commute c b) : ⁅a * c, b⁆ = ⁅a, b⁆ := by
  rw [commutatorElement_def, commutatorElement_def, mul_inv_rev, mul_assoc a c, h.eq]
  simp [mul_assoc]

lemma as_commutator {g : F m} (hs : moves R ⊆ J) (hg : g ∈ moves R) :
    ∃ (S : Finset I) (a b : F m), S.card ≤ 6 ∧ a ∈ J ∧ b ∈ J ∧ OnRoots S a ∧
      OnRoots S b ∧ ⁅a, b⁆ = g := by
  obtain ⟨i, j, k, l, q, b, hb, rfl⟩ := mem_moves.mp hg
  let T : Finset I := {i, j, k, l}
  have ht : T.card ≤ 4 := by
    have h₁ := Finset.card_insert_le i ({j, k, l} : Finset I)
    have h₂ := Finset.card_insert_le j ({k, l} : Finset I)
    have h₃ := Finset.card_insert_le k ({l} : Finset I)
    rw [Finset.card_singleton] at h₃
    unfold T; omega
  obtain ⟨p, r, hp, hr, hpr⟩ := spares (S := T) (by omega)
  have q' : Four i j p r := by
    simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hp hr
    exact ⟨q.ij, (Ne.symm hp.1), (Ne.symm hr.1), (Ne.symm hp.2.1), (Ne.symm hr.2.1), hpr⟩
  let d := shuffle m (dbl i j p r)
  let c := d * b⁻¹ * d⁻¹
  have hc : OnRoots {p, r} c := other_pair q' (seed_on _ hb)
  have hd : OnRoots T (shuffle m (dbl i j k l)) := dbl_on (by simp [T]) (by simp [T])
    (by simp [T]) (by simp [T])
  have he : b * c = ⁅b, d⁆ := by simp [c, commutatorElement_def, mul_assoc]
  refine ⟨insert p (insert r T), b * c, _, ?_, he.symm ▸ balanced hs q' hb, dbl_mem hs q, ?_, ?_,
    comm_ignore _ _ _ (hc.comm hd ?_)⟩
  · have := Finset.card_insert_le p (insert r T)
    have := Finset.card_insert_le r T
    omega
  · intro t h u
    simp only [Finset.mem_insert, not_or, T, Finset.mem_singleton] at h
    rw [Perm.mul_apply, hc _ (by simp [h.1, h.2.1]),
      (seed_on _ hb) t (by simp [h.2.2.1, h.2.2.2.1])]
  · intro t h u
    exact hd t (fun ht => h (by simp [ht])) u
  · intro t h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl <;> assumption

/- Transport between cylinders. -/
lemma lift_swap (hs : moves R ⊆ J) (i j : I) : ∃ g ∈ J, ∀ u, g (i, u) = (j, u) := by
  by_cases h : i = j
  · subst j; exact ⟨1, J.one_mem, fun _ => rfl⟩
  obtain ⟨k, l, q⟩ := fresh h
  have hb : shuffle m (swap i j) ∈ seeds R h := .inl rfl
  exact ⟨_, balanced hs q hb, fun u => by
    rw [balance_run q (seed_on _ hb) q.ik q.il, shuffle_run, swap_apply_left]⟩

lemma lift_spin (hs : moves R ⊆ J) (hm : Subgroup.closure (Set.range m) = ⊤) (i : I) (a : A) :
    ∃ g ∈ J, ∀ x u, g (i, push x u) = (i, push (rot a x) u) := by
  have ha : a ∈ Subgroup.closure (Set.range m) := hm.symm ▸ Subgroup.mem_top _
  induction ha using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨n, rfl⟩ := ha
    obtain ⟨j, hj⟩ := exists_ne i
    obtain ⟨k, l, q⟩ := fresh hj.symm
    have hb : spin i (m n) ∈ seeds R q.ij := .inr (.inr ⟨n, rfl⟩)
    refine ⟨_, balanced hs q hb, fun x u => ?_⟩
    rw [balance_run q (seed_on _ hb) q.ik q.il, spin_run, ite_eq_left rfl, rotRay_run]
  | one => exact ⟨1, J.one_mem, by intro x u; rw [rot_one]; rfl⟩
  | mul a b _ _ ia ib =>
    obtain ⟨g, hg, eg⟩ := ia
    obtain ⟨h, hh, eh⟩ := ib
    exact ⟨g * h, J.mul_mem hg hh, fun x u => by rw [Perm.mul_apply, eh, eg, rot_mul]⟩
  | inv a _ ia =>
    obtain ⟨g, hg, eg⟩ := ia
    refine ⟨g⁻¹, J.inv_mem hg, fun x u => ?_⟩
    apply g.injective
    rw [eg, ← rot_mul, mul_inv_cancel, rot_one]; simp

lemma descend (hs : moves R ⊆ J) (hm : Subgroup.closure (Set.range m) = ⊤)
    (hr : ∀ x, ∃ a, rot a x ∈ R) (h : i ≠ j) (x) :
    ∃ g ∈ J, ∀ u, g (i, u) = (j, push x u) := by
  obtain ⟨a, ha⟩ := hr x
  obtain ⟨g, hg, eg⟩ := lift_spin hs hm j a⁻¹
  obtain ⟨k, l, q⟩ := fresh h
  have hb : exchange h (rot a x) ∈ seeds R h := .inr (.inl ⟨_, ha, rfl⟩)
  refine ⟨_, J.mul_mem hg (balanced hs q hb), fun u => ?_⟩
  rw [Perm.mul_apply, balance_run q (seed_on _ hb) q.ik q.il, exchange_i, eg,
    ← rot_mul, inv_mul_cancel, rot_one]

lemma into_ball (hs : moves R ⊆ J) (hm : Subgroup.closure (Set.range m) = ⊤)
    (hr : ∀ x, ∃ a, rot a x ∈ R) (i : I) (n : ℕ) (z : Space m) :
    ∃ g ∈ J, ∀ u, Close n (g (i, u)) z := by
  induction n generalizing z with
  | zero =>
    obtain ⟨g, hg, eg⟩ := lift_swap hs i z.1
    exact ⟨g, hg, fun u => by rw [eg]; exact ⟨rfl, fun _ hk => (Nat.not_lt_zero _ hk).elim⟩⟩
  | succ n ih =>
    obtain ⟨j, hj⟩ := exists_ne z.1
    obtain ⟨g, hg, eg⟩ := ih (j, rest z.2)
    obtain ⟨f, hf, ef⟩ := descend hs hm hr hj (z.2 0)
    refine ⟨_, J.mul_mem hf hg, fun u => ?_⟩
    obtain ⟨v, hv⟩ : ∃ v, g (i, u) = (j, v) :=
      ⟨(g (i, u)).2, Prod.ext (show (g (i, u)).1 = j from (eg u).1) rfl⟩
    have hm' := (eg u).2
    rw [hv] at hm'
    rw [Perm.mul_apply, hv, ef]
    exact ⟨rfl, by simpa only [push_rest] using (show Match n v (rest z.2) from hm').push (z.2 0)⟩

lemma put_together (hs : moves R ⊆ J) (f : I ↪ X m) (hf : ∀ i, f i ∈ R)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) (S : Finset I)
    (hj : j ∉ S) (hk : k ∉ S) (hl : l ∉ S) :
    ∃ g ∈ J, (∀ i ∈ S, ∀ u, g (i, u) = (j, push (f i) u)) ∧
      ∀ i ∉ S, i ≠ j → i ≠ k → i ≠ l → ∀ u, g (i, u) = (i, u) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, J.one_mem, by simp, fun _ _ _ _ _ _ => rfl⟩
  | @insert i S hi ih =>
    simp only [Finset.mem_insert, not_or] at hj hk hl
    obtain ⟨g, hg, eg, hg'⟩ := ih hj.2 hk.2 hl.2
    have q : Four i j k l := ⟨Ne.symm hj.1, Ne.symm hk.1, Ne.symm hl.1, hjk, hjl, hkl⟩
    have hb : exchange q.ij (f i) ∈ seeds R q.ij := .inr (.inl ⟨_, hf _, rfl⟩)
    refine ⟨_, J.mul_mem (balanced hs q hb) hg, ?_, ?_⟩
    · intro t ht u
      rcases Finset.mem_insert.mp ht with rfl | ht
      · rw [Perm.mul_apply, hg' _ hi q.ij q.ik q.il, balance_run q (seed_on _ hb) q.ik q.il,
          exchange_i]
      · have hti : t ≠ i := fun e => hi (e ▸ ht)
        rw [Perm.mul_apply, eg _ ht, balance_run q (seed_on _ hb) hjk hjl,
          exchange_away q.ij q.ij.symm (.inr (f.injective.ne hti))]
    · intro t ht tj tk tl u
      simp only [Finset.mem_insert, not_or] at ht
      rw [Perm.mul_apply, hg' t ht.2 tj tk tl, balance_run q (seed_on _ hb) tk tl,
        exchange_away q.ij ht.1 (.inl tj)]

lemma compress (hs : moves R ⊆ J) (hm : Subgroup.closure (Set.range m) = ⊤)
    (hr : ∀ x, ∃ a, rot a x ∈ R) (f : I ↪ X m) (hf : ∀ i, f i ∈ R)
    {S : Finset I} (hS : S.card ≤ 6) (n) (z : Space m) :
    ∃ g ∈ J, ∀ i ∈ S, ∀ u, Close n (g (i, u)) z := by
  obtain ⟨j, hj⟩ := spare (S := S) (by omega)
  obtain ⟨k, l, hk, hl, hkl⟩ := spares (S := insert j S) (by
    rw [Finset.card_insert_of_notMem hj]; omega)
  simp only [Finset.mem_insert, not_or] at hk hl
  obtain ⟨g, hg, eg, _⟩ := put_together hs f hf (Ne.symm hk.1) (Ne.symm hl.1) hkl S hj hk.2 hl.2
  obtain ⟨b, hb, eb⟩ := into_ball hs hm hr j n z
  exact ⟨_, J.mul_mem hb hg, fun i hi u => by rw [Perm.mul_apply, eg _ hi]; exact eb _⟩

/- Normal subgroups of the forest group. -/
lemma Close.mono {s t : ℕ} {z w : Space m} (h : Close s z w) (ht : t ≤ s) : Close t z w :=
  ⟨h.1, h.2.mono ht⟩

lemma moves_ball {b : F m} (hb : Mild b) (hn : b ≠ 1) :
    ∃ (n : ℕ) (z : Space m), ∀ w, Close n w z → ¬ Close n (b w) z := by
  obtain ⟨n, z, hz⟩ : ∃ n z, ¬ Close n (b z) z := by
    by_contra! he
    exact hn (Perm.ext fun z => Prod.ext (he 0 z).1 (funext fun k => (he (k + 1) z).2 k (by omega)))
  obtain ⟨t, ht⟩ := hb n
  refine ⟨max n t, z, fun w hw he => hz ?_⟩
  have h := ht w z (hw.mono (le_max_right _ _))
  have h' := he.mono (le_max_left _ _)
  exact ⟨h.1.symm.trans h'.1, fun k hk => (h.2 k hk).symm.trans (h'.2 k hk)⟩

lemma comm_mem {N : Subgroup (F m)} (hn : RelNormal J N)
    {a b n : F m} (ha : a ∈ J) (hb : b ∈ J) (hnn : n ∈ N)
    (he : Commute (n * a⁻¹ * n⁻¹) b) : ⁅a, b⁆ ∈ N := by
  have ht : ⁅a, n⁆ ∈ N := N.mul_mem (hn a ha n hnn) (N.inv_mem hnn)
  have hu : ⁅⁅a, n⁆, b⁆ ∈ N := by
    rw [commutatorElement_def, mul_assoc, mul_assoc, ← mul_assoc b]
    exact N.mul_mem ht (hn b hb _ (N.inv_mem ht))
  rw [show ⁅a, n⁆ = a * (n * a⁻¹ * n⁻¹) by simp [commutatorElement_def, mul_assoc],
    comm_ignore _ _ _ he] at hu
  exact hu

lemma force_moves (hs : moves R ⊆ J) (hm : Subgroup.closure (Set.range m) = ⊤)
    (hr : ∀ x, ∃ a, rot a x ∈ R) (f : I ↪ X m) (hf : ∀ i, f i ∈ R)
    {N : Subgroup (F m)} (hn : RelNormal J N) (ht : N ≤ tame m) (hne : N ≠ ⊥) : moves R ⊆ N := by
  obtain ⟨d, hd, hne'⟩ := not_forall.mp (mt (Subgroup.eq_bot_iff_forall N).mpr hne) |>.imp
    (fun d h => not_imp.mp h)
  obtain ⟨n, z, hz⟩ := moves_ball (ht hd).1 hne'
  intro y hy
  obtain ⟨S, a, b, hS, ha, hb, ea, eb, rfl⟩ := as_commutator hs hy
  obtain ⟨g, hg, eg⟩ := compress hs hm hr f hf hS n z
  let c := g⁻¹ * d * g
  have hc : c ∈ N := by simpa [c] using hn _ (J.inv_mem hg) d hd
  apply comm_mem hn ha hb hc
  apply Perm.Disjoint.commute
  intro w
  obtain ⟨⟨i, u⟩, rfl⟩ := c.surjective w
  by_cases hi : i ∈ S
  · right
    have hout : (c (i, u)).1 ∉ S := by
      intro h
      have hy := eg _ h (c (i, u)).2
      rw [Prod.mk.eta] at hy
      apply hz _ (eg _ hi u)
      simpa [c] using hy
    exact eb _ hout _
  · left
    simpa using ea.inv i hi u

def single (i : I) (g : D m) : Forest m := fun k => if k = i then g else 1

lemma single_cont (i : I) : Continuous (single (m := m) i) := by
  apply continuous_pi
  intro j
  by_cases h : j = i
  · simp only [single, ite_eq_left h]; exact continuous_id
  · simp only [single, ite_eq_right h]; exact continuous_const

lemma single_one (i : I) : single (m := m) i 1 = 1 := by funext j; simp [single]

lemma single_conj {t : F m} {x : X m} (ht : ∀ u, t (i, u) = (j, push x u)) (g : D m) :
    t * em m (single i g) * t⁻¹ = em m (single j (copy x g)) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Perm.ext
  rintro ⟨k, u⟩
  rw [Perm.mul_apply, em_run, Perm.mul_apply]
  by_cases hi : k = i
  · subst k
    simp [single, ht, em_run, copy_here]
  rw [show single i g k = 1 by simp [single, hi]]
  change t (k, u) = em m _ (t (k, u))
  obtain ⟨l, v, hl⟩ : ∃ l v, t (k, u) = (l, v) := ⟨_, _, rfl⟩
  rw [hl, em_run]
  by_cases he : l = j
  · subst l
    have hv : v 0 ≠ x := by
      intro h
      have hh := ht (rest v)
      rw [← h, push_rest, ← hl] at hh
      exact hi (congrArg Prod.fst (t.injective hh.symm))
    rw [show single j (copy x g) j = copy x g by simp [single], ← push_rest v,
      copy_away hv]
  · simp [single, he]

lemma single_mem [Infinite A] (hs : moves R ⊆ J) (hm : Subgroup.closure (Set.range m) = ⊤)
    (hr : ∀ x, ∃ a, rot a x ∈ R) (hc : IsClosed (em m ⁻¹' (J : Set (F m))))
    {G : Subgroup (F m)} (hn : RelNormal G J) (hem : Set.range (em m) ⊆ G)
    (i : I) (g : D m) : em m (single i g) ∈ J := by
  have : Infinite (X m) := letters_infinite m
  obtain ⟨j, hj⟩ := exists_ne i
  let v := single i g
  have ht : Tendsto (fun x => (single j (copy x g))⁻¹ * v) cofinite (𝓝 v) := by
    have ht' := ((single_cont j).tendsto 1).comp (copies_vanish (m := m) (fun _ => g))
    simpa only [Function.comp_def, single_one, inv_one, one_mul] using!
      ht'.inv.mul (tendsto_const_nhds (x := v))
  apply hc.mem_of_tendsto ht
  apply Eventually.of_forall
  intro x
  obtain ⟨t, ht, et⟩ := descend hs hm hr hj.symm x
  change em m ((single j (copy x g))⁻¹ * v) ∈ J
  rw [map_mul, map_inv, ← single_conj et, mul_inv_rev, mul_inv_rev, inv_inv]
  have hv : em m v ∈ G := hem (Set.mem_range_self v)
  have hd := hn _ (G.inv_mem hv) _ (J.inv_mem ht)
  simpa only [inv_inv, mul_assoc, v] using J.mul_mem ht hd

lemma all_single {N : Subgroup (F m)} (hs : ∀ i g, em m (single i g) ∈ N) :
    Set.range (em m) ⊆ N := by
  rintro _ ⟨v, rfl⟩
  have h (S : Finset I) : em m (fun i => if i ∈ S then v i else 1) ∈ N := by
    induction S using Finset.induction_on with
    | empty =>
      have he : (fun i => if i ∈ (∅ : Finset I) then v i else 1) = (1 : Forest m) := by
        funext i; simp
      rw [he, map_one]; exact N.one_mem
    | @insert i S hi ih =>
      have he : (fun j => if j ∈ insert i S then v j else 1) =
          single i (v i) * (fun j => if j ∈ S then v j else 1) := by
        funext j
        by_cases h : j = i <;> simp [single, h, hi]
      rw [he, map_mul]
      exact N.mul_mem (hs _ _) ih
  simpa using h Finset.univ

lemma finite_moves [Infinite A] (hm : Subgroup.closure (Set.range m) = ⊤) :
    ∃ s : Set (F m), s.Finite ∧ s ⊆ Chart.good (em m) ∧
      let G := Subgroup.closure (Set.range (em m) ∪ s)
      ∀ N : Subgroup (F m), N ≤ G → RelNormal G N → IsClosed (em m ⁻¹' N) → N ≠ ⊥ → G ≤ N := by
  obtain ⟨U, hu, hu'⟩ := representatives m
  have : Infinite (X m) := letters_infinite m
  let f : I ↪ X m := (Fin.valEmbedding : I ↪ ℕ).trans (Infinite.natEmbedding _)
  let R := U ∪ Set.range f
  have hr : ∀ x, ∃ a, rot a x ∈ R := fun x => (hu' x).imp fun _ h => .inl h
  have hf : ∀ i, f i ∈ R := fun i => .inr (Set.mem_range_self _)
  refine ⟨moves R, moves_finite (hu.union (Set.finite_range f)),
    fun _ h => (moves_good R h).1, ?_⟩
  intro G N hN hn hc hne
  have hs : moves R ⊆ G := fun _ h => Subgroup.subset_closure (.inr h)
  have hem : Set.range (em m) ⊆ G := fun _ h => Subgroup.subset_closure (.inl h)
  have ht : G ≤ tame m := (Subgroup.closure_le _).mpr
    (Set.union_subset (Set.range_subset_iff.mpr tame_em) (fun _ h => (moves_good R h).2))
  have hmoves := force_moves hs hm hr f hf hn (hN.trans ht) hne
  exact (Subgroup.closure_le _).mpr (Set.union_subset
    (all_single (single_mem hmoves hm hr hc hn hem)) hmoves)

lemma open_forest_exists [Infinite A] (m : Fin 3 → A) (hm : Subgroup.closure (Set.range m) = ⊤) :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G)
      (j : Forest m →* G), Injective j ∧ Continuous j ∧ IsOpenMap j ∧
        SecondCountableTopology G ∧ IsInClassS G := by
  obtain ⟨s, hs, hc, hn⟩ := finite_moves hm
  let G := Subgroup.closure (Set.range (em m) ∪ s)
  have hgood : G ≤ Chart.good (em m) := (Subgroup.closure_le _).mpr (Set.union_subset
    (Set.range_subset_iff.mpr (Chart.good_self _)) hc)
  have hmem (k) : em m k ∈ G := Subgroup.subset_closure (.inl (Set.mem_range_self _))
  let j := (em m).codRestrict G hmem
  have hj : Injective j := fun _ _ h => em_inj m (congrArg Subtype.val h)
  have hnear (g : G) : Chart.Near j g := by
    have h : Chart.Near (em m) g.val := (hgood g.property).1
    intro U hU
    have hx : G.subtype '' U ∈ map (em m) (𝓝 1) := by
      change (em m) ⁻¹' (G.subtype '' U) ∈ 𝓝 1
      apply mem_of_superset (mem_map.mp hU)
      exact fun k hk => ⟨j k, hk, rfl⟩
    have hy := h hx
    apply mem_of_superset (mem_map.mp (mem_map.mp hy))
    intro k hk
    obtain ⟨z, hz, he⟩ := hk
    have he' : z = g * j k * g⁻¹ := Subtype.ext he
    change g * j k * g⁻¹ ∈ U
    exact he' ▸ hz
  obtain ⟨t, ht, h2, hct, ho⟩ := Chart.open_topology j hj hnear
  have hsc := treeSecond hm
  have hk : IsCompact (Set.range j) := isCompact_range hct
  have hi : (Set.range j).Infinite := Set.infinite_range_of_injective hj
  let T := Set.range j ∪ G.subtype ⁻¹' s
  have hT : IsCompact T := hk.union (hs.preimage G.subtype_injective.injOn).isCompact
  have hgen : Subgroup.closure T = ⊤ := by
    apply Subgroup.map_injective G.subtype_injective
    rw [Subgroup.map_top, G.subtype_range]
    apply le_antisymm
    · rintro _ ⟨z, _, rfl⟩; exact z.property
    · apply (Subgroup.closure_le _).mpr
      rintro z (⟨k, rfl⟩ | hz)
      · exact ⟨j k, Subgroup.subset_closure (.inl (Set.mem_range_self k)), rfl⟩
      · exact ⟨⟨z, Subgroup.subset_closure (.inr hz)⟩, Subgroup.subset_closure (.inr hz), rfl⟩
  refine ⟨G, inferInstance, t, j, hj, hct, ho, Chart.countable_base j hj hct ho T hT hgen,
    ht, h2, Chart.disconnected j hj ho,
    hk.locallyCompactSpace_of_mem_nhds_of_group (ho.isOpen_range.mem_nhds (Set.mem_range_self 1)),
    fun hd => hi hk.finite_of_discrete, ⟨T, hT, hgen⟩, hj.nontrivial, ?_⟩
  intro L hL hcl
  by_cases hb : L = ⊥
  · exact .inl hb
  right
  let M := L.map G.subtype
  have hm' : M ≤ G := by rintro _ ⟨z, _, rfl⟩; exact z.property
  have hnorm : RelNormal G M := by
    rintro z hz _ ⟨n, hn', rfl⟩
    exact ⟨_, hL.conj_mem n hn' ⟨z, hz⟩, rfl⟩
  have hcl' : IsClosed (em m ⁻¹' (M : Set (F m))) := by
    have he : em m ⁻¹' (M : Set (F m)) = j ⁻¹' (L : Set G) := by
      ext k
      constructor
      · rintro ⟨z, hz, he⟩
        change j k ∈ L
        exact (show z = j k from Subtype.ext he) ▸ hz
      · exact fun hk => ⟨j k, hk, rfl⟩
    rw [he]; exact hcl.preimage hct
  apply Subgroup.map_injective G.subtype_injective
  rw [Subgroup.map_top, G.subtype_range]
  exact le_antisymm hm' (hn M hm' hnorm hcl' (mt
    (L.map_eq_bot_iff_of_injective G.subtype_injective).mp hb))

lemma simple_overgroup [Infinite A] (m : Fin 3 → A) (hm : Subgroup.closure (Set.range m) = ⊤) :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
      Recurs (D m) G ∧ SecondCountableTopology G ∧ IsInClassS G := by
  obtain ⟨G, gg, tg, j, hj, hc, ho, hsc, hS⟩ := open_forest_exists m hm
  have := hS.1
  let e : Forest m ≃* D m × ({i : I // i ≠ 0} → D m) := {
    toEquiv := Equiv.piSplitAt (0 : I) (fun _ => D m)
    map_mul' := fun _ _ => rfl }
  let d := (Homeomorph.piSplitAt (0 : I) (fun _ => D m)).symm
  exact ⟨G, gg, tg, recurs_of_open (j.comp e.symm.toMonoidHom) (hj.comp e.symm.injective)
    (hc.comp d.continuous) (ho.comp d.isOpenMap), hsc, hS⟩

end Tree

/- The group with free vertex lamps, and a compatible simple group. -/
lemma exists_lamp_action [Infinite A] (m : Fin 3 → A) (hm : Subgroup.closure (Set.range m) = ⊤) :
    ∃ (D G : Type) (_ : Group D) (_ : Group G) (_ : TopologicalSpace G) (c : V A → D →* Bit),
      Full c ∧ (∀ i ∈ entries m c, SplitChar i) ∧
      (∀ i ∈ entries m c, ∀ g, i g ≠ 1 → TestAt g i) ∧
      (∀ g, g ≠ 1 → ∃ i ∈ entries m c, TestAt g i) ∧
      Recurs D G ∧ SecondCountableTopology G ∧ IsInClassS G := by
  obtain ⟨G, gg, tg, hh⟩ := Tree.simple_overgroup m hm
  refine ⟨Tree.D m, G, inferInstance, gg, tg, Tree.character m, Tree.full m, ?_, ?_, ?_, hh⟩
  · rw [Tree.entries_eq]
    rintro _ ⟨i, rfl⟩
    exact Tree.split_key i
  · rw [Tree.entries_eq]
    rintro _ ⟨i, rfl⟩
    exact Tree.test_flip i
  · intro g hg
    obtain ⟨i, hi⟩ := Tree.test_nontrivial g hg
    rw [Tree.entries_eq]
    exact ⟨_, Set.mem_range_self i, hi⟩

end Decorated

open Decorated

/- A single marked group is recoverable from its character code. -/
lemma exists_envelope [Infinite A] (m : Fin 3 → A) (h : Subgroup.closure (Set.range m) = ⊤) :
    ∃ (D G : Type) (_ : Group D) (_ : Group G) (_ : TopologicalSpace G) (C : RootCode D),
      Nonempty (Records C.chars m) ∧ Recurs D G ∧ SecondCountableTopology G ∧ IsInClassS G := by
  obtain ⟨D, G, gd, gg, tg, c, hc, hs, hf, hn, hr, ht, hG⟩ := exists_lamp_action m h
  exact ⟨D, G, gd, gg, tg, ⟨entries m c, hc.nonzero, ⟨_, .inl ⟨V.hub 1, rfl⟩⟩, hs,
    connected_entries h, hf, hn⟩, hc.records m, hr, ht, hG⟩

/- Binary root codes and simple envelopes. -/
lemma exists_root_family :
    ∃ (D G : (ℕ → Bool) → Type) (_ : ∀ i, Group (D i)) (_ : ∀ i, Group (G i))
      (_ : ∀ i, TopologicalSpace (G i)) (C : ∀ i, RootCode (D i)),
      (∀ i j, i ≠ j → ∀ e : (D i →* Bit) ≃* (D j →* Bit), e '' (C i).chars ≠ (C j).chars) ∧
      (∀ i, Recurs (D i) (G i)) ∧ (∀ i, SecondCountableTopology (G i)) ∧
      ∀ i, IsInClassS (G i) := by
  have : ∀ f, Infinite (Marked.Carrier f) := Marked.infinite_carrier
  choose D G gD gG tG C hR hr hc hs using fun f =>
    exists_envelope (Marked.mark f) (Marked.mark_generates f)
  exact ⟨D, G, gD, gG, tG, C, fun i j hij e he =>
    hij (Records.recover (hR i).some (hR j).some e he), hr, hc, hs⟩

lemma exists_recurrent_factors :
    ∃ (D G : (ℕ → Bool) → Type) (_ : ∀ i, Group (D i)) (_ : ∀ i, Group (G i))
      (_ : ∀ i, TopologicalSpace (G i)), (∀ i, Rigid (D i)) ∧
      (∀ i j, i ≠ j → ¬ Nonempty (D i ≃* D j)) ∧ (∀ i, Recurs (D i) (G i)) ∧
      (∀ i, SecondCountableTopology (G i)) ∧ ∀ i, IsInClassS (G i) := by
  obtain ⟨D, G, gD, gG, tG, C, h, hr, hc, hs⟩ := exists_root_family
  exact ⟨D, G, gD, gG, tG, fun i => (C i).rigid,
    fun i j hij ⟨e⟩ => h i j hij e.monoidHomCongrLeft ((C i).transport (C j) e), hr, hc, hs⟩

lemma uncountable_boolSeq : Uncountable (ℕ → Bool) := by
  refine ⟨fun hc => ?_⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hf fun m => !(f m m)
  simpa using congrFun hn n

/--
**Uncountably many local isomorphism classes of simple tdlc groups.** There is a family
$(G_i)_{i \in I}$ of groups in Caprace's class $\mathcal{S}$ (non-discrete, compactly generated,
topologically simple, totally disconnected, locally compact Hausdorff topological groups), indexed
by an uncountable set $I$, such that $G_i$ and $G_j$ are not locally isomorphic whenever $i \ne j$.
This answers Kourovka Notebook Problem 19.22 (P.-E. Caprace) in the affirmative.

Source: E. I. Khukhro and V. D. Mazurov
(eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue
(2026), Problem 19.22 (P.-E. Caprace) (not read; unverified);
resolution: I. Castellano, J. Fariña-Asategui, M. E.
Garciarena, B. Marchionna, M. Quick, C. D. Reid, S. M. Smith, S. Tornier, M. Vannacci and J. S.
Wilson, Uncountably many local isomorphism types of compactly generated simple groups, preprint,
arXiv:2609.17410 (2026), Theorem A: there exist 2^ℵ₀ many non-discrete compactly generated simple
tdlc groups which are not pairwise locally isomorphic, https://arxiv.org/abs/2609.17410.
-/
public theorem uncountablyManyLocalIsomorphismClasses_holds :
    uncountablyManyLocalIsomorphismClasses := by
  have := uncountable_boolSeq
  obtain ⟨D, G, gD, gG, tG, hd, hn, hr, hc, hs⟩ := exists_recurrent_factors
  exact of_recurrent_factors D G hd hn hr hc hs

end MathlibExt.GroupTheory.LocalIsomorphismClassesSimpleTdlcKourovka19Problem22Wanted
