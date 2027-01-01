/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Finite support for the quotient by the second centre

For a locally normal group $G$, a family of homomorphisms from $G/\zeta_2(G)$ to finite groups
separates points. Each element has nonidentity image under only finitely many of these maps.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Archive of Solved Problems, Problem 1.9 (Yu. M. Gorchakov)
(not read; unverified).

UnsolvedMath record UM-00700007 (`KOU-1.9`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

namespace MathlibExt.GroupTheory.LocallyNormalSecondCentreQuotientKourovka1Problem9Wanted

@[expose] public section

/-- Local normality of a group $G$ means that for each finite $S \subseteq G$ there is a
normal subgroup $N$ of $G$ with $S \subseteq N$ and $|N| < \infty$. -/
def IsLocallyNormal (G : Type*) [Group G] : Prop :=
  ∀ S : Finset G, ∃ N : Subgroup G, N.Normal ∧ (N : Set G).Finite ∧ (S : Set G) ⊆ N

/-- The assertion that for each locally normal group $G$ there are finite groups $H_i$ and
an injective homomorphism $f : G/\zeta_2(G) \to \prod_{i \in I} H_i$ such that
$\{i \in I : f(x)_i \ne 1\}$ is finite for every coset $x$. Here $\zeta_2(G)$ is the second
term of the upper central series, and $G$, $I$ and the $H_i$ belong to `Type`. -/
def locallyNormalModSecondCentreEmbedsInDirectProduct : Prop :=
  ∀ (G : Type) [Group G], IsLocallyNormal G →
    ∃ (ι : Type) (H : ι → Type) (_ : ∀ i, Group (H i)) (_ : ∀ i, Finite (H i))
      (f : G ⧸ Subgroup.upperCentralSeries G 2 →* ((i : ι) → H i)),
      Function.Injective f ∧ ∀ x, {i | f x i ≠ 1}.Finite

end

open Subgroup Cardinal
open scoped commutatorElement

variable {G : Type} [Group G]

private structure Tests (G : Type) [Group G] where
  U : G → Subgroup G
  normal : ∀ x, (U x).Normal
  index : ∀ x, (U x).FiniteIndex
  centralizes : ∀ x, U x ≤ centralizer {x}

private lemma exists_tests (h : IsLocallyNormal G) : Nonempty (Tests G) := by
  classical
  choose N hn hf hs using h
  have : ∀ x, (N {x}).Normal := fun x => hn {x}
  let U (x : G) := (MulAut.conjNormal (H := N {x})).ker
  refine ⟨U, fun _ => inferInstance, fun x => ?_, fun x g hg => ?_⟩
  · have : Finite (N {x}) := (hf {x}).to_subtype
    exact finiteIndex_ker _
  · have hx : x ∈ N {x} := hs {x} (by simp)
    have he := DFunLike.congr_fun (MonoidHom.mem_ker.mp hg) (⟨x, hx⟩ : N {x})
    have hc : g * x * g⁻¹ = x := congrArg Subtype.val he
    rw [mem_centralizer_iff]
    simpa only [Set.forall_mem_singleton] using (mul_inv_eq_iff_eq_mul.mp hc).symm

namespace Tests

variable (p : Tests G)

-- `part t` is a finite-index normal subgroup. Modulo `cut D t`, it is central.
private def part (t : Finset G) : Subgroup G := ⨅ x ∈ t, p.U x

private def cut (D : Subgroup G) (t : Finset G) : Subgroup G := ⁅p.part t, ⊤⁆ ⊔ D

private instance part_normal (t : Finset G) : (p.part t).Normal :=
  normal_iInf_normal fun x => normal_iInf_normal fun _ => p.normal x

private instance part_index (t : Finset G) : (p.part t).FiniteIndex :=
  finiteIndex_iInf' _ fun x _ => p.index x

private instance cut_normal (D : Subgroup G) [D.Normal] (t : Finset G) :
    (p.cut D t).Normal := by unfold cut; infer_instance

private lemma cut_anti (D : Subgroup G) {s t : Finset G} (hst : s ⊆ t) :
    p.cut D t ≤ p.cut D s := by
  have h : p.part t ≤ p.part s := iInf₂_mono' fun x hx => ⟨x, hst hx, le_rfl⟩
  exact sup_le_sup (commutator_mono h le_rfl) le_rfl

private lemma transfer {N : Subgroup G} [N.Normal] {t : Finset G} {g a y : G}
    (hN : ⁅p.part t, ⊤⁆ ≤ N) (h : y * a⁻¹ ∈ p.part t) (ha : ⁅g, a⁆ ∈ N) : ⁅g, y⁆ ∈ N := by
  have hb : ⁅g, y * a⁻¹⁆ ∈ N := by
    rw [← commutatorElement_inv]
    exact N.inv_mem (hN (commutator_mem_commutator h (mem_top g)))
  convert N.mul_mem hb (Normal.conj_mem _ ha (y * a⁻¹)) using 1
  group

private lemma representatives (t : Finset G) (A : Set G) :
    ∃ r : Finset G, ↑r ⊆ A ∧ ∀ g ∈ A, ∃ a ∈ r, g * a⁻¹ ∈ p.part t := by
  classical
  let q := QuotientGroup.mk' (p.part t)
  obtain ⟨r, hr, hf, he⟩ := (Set.toFinite (q '' A)).exists_subset_finite_image_eq
    (f := q) (s := A) (Set.Subset.refl _)
  refine ⟨hf.toFinset, by simpa using hr, fun g hg => ?_⟩
  have hg' : q g ∈ q '' r := by rw [he]; exact ⟨g, hg, rfl⟩
  obtain ⟨a, ha, eq⟩ := hg'
  refine ⟨a, hf.mem_toFinset.mpr ha, ?_⟩
  rw [← div_eq_mul_inv]
  exact QuotientGroup.eq_iff_div_mem.mp eq.symm

-- A family with the same intersection as all cuts on X. For each g only finitely many
-- members fail to contain every commutator of g.
private def Sparse (X : Set G) (D : Subgroup G) : Prop :=
  ∃ S : Set (Subgroup G),
    (∀ N ∈ S, N.Normal ∧ D ≤ N ∧ ∃ t : Finset G, ↑t ⊆ X ∧ p.cut D t ≤ N) ∧
    (∀ g : G, {N ∈ S | ∃ y, ⁅g, y⁆ ∉ N}.Finite) ∧
    ∀ x : G, (∀ N ∈ S, x ∈ N) → ∀ t : Finset G, ↑t ⊆ X → x ∈ p.cut D t

private lemma sparse_finite {X : Set G} (hX : X.Finite) (D : Subgroup G) [D.Normal] :
    p.Sparse X D := by
  obtain ⟨t, rfl⟩ := hX.exists_finset_coe
  refine ⟨{p.cut D t}, ?_, fun g => (Set.finite_singleton _).subset fun _ h => h.1, ?_⟩
  · rintro N (rfl : N = _)
    exact ⟨inferInstance, le_sup_right, t, Set.Subset.refl _, le_rfl⟩
  · intro x hx u hu
    exact p.cut_anti D (show u ⊆ t from hu) (hx _ rfl)

omit [Group G] in
private lemma finite_stages {ι : Type} [LinearOrder ι] [WellFoundedLT ι] {M : Set G}
    (hm : M.Finite) (P : ι → Prop) (Q : ι → G → Prop)
    (w : ∀ i, P i → ∃ c ∈ M, Q i c ∧ {j | i < j ∧ Q j c}.Finite) : {i | P i}.Finite := by
  let T (c : G) := {i | Q i c ∧ {j | i < j ∧ Q j c}.Finite}
  have hf (c : G) : (T c).Finite := by
    rcases (T c).eq_empty_or_nonempty with he | hn
    · rw [he]; exact Set.finite_empty
    let m := wellFounded_lt.min (T c) hn
    have h : m ∈ T c := wellFounded_lt.min_mem _ _
    refine (h.2.insert m).subset fun j hj => ?_
    rcases (not_lt.mp (wellFounded_lt.not_lt_min _ hj) : m ≤ j).eq_or_lt with rfl | hl
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨hl, hj.1⟩
  refine (hm.biUnion (t := T) fun c _ => hf c).subset fun i hi => ?_
  obtain ⟨c, hc, ht⟩ := w i hi
  exact Set.mem_biUnion hc ht

-- Stage i uses tests on Y i modulo A i. The two compatibility conditions concern
-- representatives for earlier tests and the restrictions of cuts to A i, respectively.
private lemma glue (h : IsLocallyNormal G) {ι : Type} [LinearOrder ι] [WellFoundedLT ι]
    {X : Set G} (D : Subgroup G) [D.Normal] (Y : ι → Set G) (A : ι → Subgroup G)
    (hA : ∀ i, (A i).Normal) (hY : ∀ i, Y i ⊆ X)
    (cover : ∀ t : Finset G, ↑t ⊆ X → ∃ i, ↑t ⊆ Y i)
    (reps : ∀ i, ∀ t : Finset G, ↑t ⊆ Y i →
      ∀ g : G, ∃ a, g * a⁻¹ ∈ p.part t ∧ {j | i < j ∧ a ∉ A j}.Finite)
    (sep : ∀ i, A i = ⊥ ∨ ∀ t : Finset G, ↑t ⊆ Y i →
      ∃ j < i, ∃ u : Finset G, ↑u ⊆ Y j ∧ ↑u ⊆ Y i ∧ p.cut D u ⊓ A i ≤ p.cut D t)
    (ih : ∀ i, p.Sparse (Y i) (A i ⊔ D)) : p.Sparse X D := by
  classical
  unfold Sparse at ih
  choose S hS hf hs using ih
  refine ⟨⋃ i, S i, ?_, ?_, ?_⟩
  · intro N hn
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hn
    obtain ⟨hnorm, hle, t, ht, hcut⟩ := hS i N hi
    exact ⟨hnorm, le_sup_right.trans hle, t, ht.trans (hY i),
      (sup_le_sup le_rfl le_sup_right).trans hcut⟩
  · intro g
    obtain ⟨M, hn, hm, hg⟩ := h {g}
    have hg' : g ∈ M := hg (by simp)
    let T (i : ι) := {N ∈ S i | ∃ y, ⁅g, y⁆ ∉ N}
    have hT : {i | (T i).Nonempty}.Finite := by
      apply finite_stages hm _ (fun i c => ∃ N ∈ S i, c ∉ N)
      rintro i ⟨N, hi, y, hy⟩
      obtain ⟨hnorm, _, t, ht, hcut⟩ := hS i N hi
      obtain ⟨a, ha, hfa⟩ := reps i t ht y
      have hne : ⁅g, a⁆ ∉ N := fun hc => hy (p.transfer (le_sup_left.trans hcut) ha hc)
      refine ⟨⁅g, a⁆, commutator_le_left M ⊤ (commutator_mem_commutator hg' (mem_top a)),
        ⟨N, hi, hne⟩, hfa.subset ?_⟩
      rintro j ⟨hij, K, hk, hc⟩
      exact ⟨hij, fun haj => hc ((hS j K hk).2.1 (mem_sup_left
        (commutator_le_right ⊤ (A j) (commutator_mem_commutator (mem_top g) haj))))⟩
    refine (hT.biUnion (t := T) fun i _ => hf i g).subset ?_
    rintro N ⟨hn, hy⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hn
    exact Set.mem_biUnion (show (T i).Nonempty from ⟨N, hi, hy⟩) ⟨hi, hy⟩
  · intro x hx t ht
    have hall (i : ι) (v : Finset G) (hv : ↑v ⊆ Y i) : x ∈ p.cut D v ⊔ A i := by
      have hmem := hs i x (fun N hN => hx N (Set.mem_iUnion.mpr ⟨i, hN⟩)) v hv
      rwa [cut, sup_assoc, sup_comm D (A i)]
    obtain ⟨i, hi⟩ := cover t ht
    clear ht
    induction i using (wellFounded_lt (α := ι)).induction generalizing t with
    | h i ind =>
      rcases sep i with hbot | hi'
      · simpa only [hbot, sup_bot_eq] using hall i t hi
      obtain ⟨j, hj, u, hu, hui, hu'⟩ := hi' t hi
      have hxu := ind j hj u hu
      obtain ⟨b, hb, a, ha, hba⟩ := mem_sup_of_normal_right.mp
        (hall i (t ∪ u) (by simpa using Set.union_subset hi hui))
      have hbu : b ∈ p.cut D u := p.cut_anti D Finset.subset_union_right hb
      have hau := (p.cut D u).mul_mem_cancel_left hbu |>.mp (hba.symm ▸ hxu)
      rw [← hba]
      exact (p.cut D t).mul_mem (p.cut_anti D Finset.subset_union_left hb) (hu' ⟨hau, ha⟩)

-- A single finite test suffices to determine membership in all cuts on a finite set M.
private lemma detect (X : Set G) (D : Subgroup G) {M : Set G} (hm : M.Finite) :
    ∃ u : Finset G, ↑u ⊆ X ∧ ∀ x ∈ M, x ∈ p.cut D u →
      ∀ t : Finset G, ↑t ⊆ X → x ∈ p.cut D t := by
  classical
  induction M, hm using Set.Finite.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | @insert a s _ _ ih =>
    obtain ⟨u, hu, hd⟩ := ih
    have : ∃ v : Finset G, ↑v ⊆ X ∧ (a ∈ p.cut D v →
        ∀ t : Finset G, ↑t ⊆ X → a ∈ p.cut D t) := by
      by_cases ha : ∀ t : Finset G, ↑t ⊆ X → a ∈ p.cut D t
      · exact ⟨∅, by simp, fun _ => ha⟩
      push Not at ha
      obtain ⟨v, hv, ha⟩ := ha
      exact ⟨v, hv, fun h => (ha h).elim⟩
    obtain ⟨v, hv, ha⟩ := this
    refine ⟨u ∪ v, by simpa using Set.union_subset hu hv, ?_⟩
    rintro x (rfl | hx) h
    · exact ha (p.cut_anti D Finset.subset_union_right h)
    · exact hd x hx (p.cut_anti D Finset.subset_union_left h)

private lemma sparse_countable (h : IsLocallyNormal G) {X : Set G} (hX : X.Countable)
    (D : Subgroup G) [D.Normal] : p.Sparse X D := by
  classical
  rcases X.eq_empty_or_nonempty with rfl | hx
  · exact p.sparse_finite Set.finite_empty D
  obtain ⟨f, hf⟩ := hX.exists_eq_range hx
  let u (n : ℕ) := (Finset.range n).image f
  have hu : Monotone u := fun _ _ hle => Finset.image_mono f (Finset.range_mono hle)
  have hux (n : ℕ) : ↑(u n) ⊆ X := by
    rw [hf]; exact fun _ hx => (Finset.mem_image.mp hx).imp fun _ hy => hy.2
  have cofinal (t : Finset G) (ht : ↑t ⊆ X) : ∃ n, ↑t ⊆ (u n : Set G) := by
    have hd : Monotone fun n => (u n : Set G) := fun _ _ h => hu h
    apply hd.directed_le.exists_mem_subset_of_finset_subset_biUnion
    intro x hx
    have hxf : x ∈ Set.range f := hf ▸ ht hx
    obtain ⟨n, rfl⟩ := hxf
    exact Set.mem_iUnion.mpr ⟨n + 1, Finset.mem_image.mpr ⟨n, by simp, rfl⟩⟩
  choose r _ hr using fun t => p.representatives t Set.univ
  choose M hn hm hrep using fun n => h ((u n).powerset.biUnion r)
  choose d hd hdet using fun n => p.detect X D (hm n)
  let A (n : ℕ) : Subgroup G := Nat.casesOn (motive := fun _ => Subgroup G) n ⊥ M
  have hA : ∀ i, (A i).Normal := by
    rintro (_ | i)
    · exact normal_bot
    · exact hn i
  let Y (n : ℕ) : Set G := ↑(u n ∪ (Finset.range (n + 1)).biUnion d)
  have hY (n : ℕ) : Y n ⊆ X := by
    intro x hx
    rcases Finset.mem_union.mp hx with hu' | hd'
    · exact hux n hu'
    obtain ⟨k, _, hdk⟩ := Finset.mem_biUnion.mp hd'
    exact hd k hdk
  refine p.glue h D Y A hA hY ?_ ?_ ?_ fun i =>
    p.sparse_finite (Finset.finite_toSet _) (A i ⊔ D)
  · intro t ht
    obtain ⟨n, hn⟩ := cofinal t ht
    exact ⟨n, fun _ hx => Finset.mem_union_left _ (hn hx)⟩
  · intro i t ht g
    obtain ⟨k, hk⟩ := cofinal t (ht.trans (hY i))
    obtain ⟨a, ha, hg⟩ := hr t g trivial
    refine ⟨a, hg, (Set.finite_Iic k).subset ?_⟩
    rintro (_ | j) hj
    · exact Nat.zero_le _
    by_contra hle
    have hkj : k ≤ j := Nat.le_of_lt_succ (lt_of_not_ge hle)
    exact hj.2 (hrep j (Finset.mem_biUnion.mpr ⟨t, Finset.mem_powerset.mpr
      (fun _ hx => hu hkj (hk hx)), ha⟩))
  · rintro (_ | i)
    · exact Or.inl rfl
    right
    intro t ht
    have hsub (n : ℕ) (hin : i ≤ n) : ↑(d i) ⊆ Y n := fun x hx =>
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr
        (Nat.lt_succ_of_le hin), hx⟩)
    exact ⟨i, Nat.lt_succ_self i, d i, hsub i le_rfl, hsub _ i.le_succ,
      fun x hx => hdet i x hx.2 hx.1 t (ht.trans (hY _))⟩

omit [Group G] in
private lemma hull (F : Finset G → Finset G) :
    ∃ C : Set G → Set G, Monotone C ∧ (∀ s, s ⊆ C s) ∧
      (∀ s, ∀ t : Finset G, ↑t ⊆ C s → ↑(F t) ⊆ C s) ∧
      ∀ s, #(C s) ≤ max #s ℵ₀ := by
  classical
  let step (s : Set G) := s ∪ ⋃ t : Finset G, ⋃ (_ : ↑t ⊆ s), (F t : Set G)
  have grow (s : Set G) : s ⊆ step s := Set.subset_union_left
  have mono : Monotone step := by
    intro s u hsu x hx
    rcases hx with hx | hx
    · exact Or.inl (hsu hx)
    obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.mp hx
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨t, ht.trans hsu, hxt⟩)
  have bound (s : Set G) (c : Cardinal) (hc : ℵ₀ ≤ c) (hs : #s ≤ c) : #(step s) ≤ c := by
    have hf : #(Finset s) ≤ c := by
      cases finite_or_infinite s with
      | inl h => exact mk_le_aleph0.trans hc
      | inr h => rwa [mk_finset_of_infinite]
    let T (v : Finset s) := (F (v.image Subtype.val) : Set G)
    have ht : step s ⊆ s ∪ ⋃ v, T v := by
      rintro x (hx | hx)
      · exact Or.inl hx
      obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.mp hx
      have him : ↑t ⊆ Subtype.val '' (Set.univ : Set s) := by simpa using ht
      obtain ⟨v, _, rfl⟩ := Finset.subset_set_image_iff.mp him
      exact Or.inr (Set.mem_iUnion.mpr ⟨v, hxt⟩)
    refine (mk_le_mk_of_subset ht).trans ((mk_union_le _ _).trans ?_)
    have hT : #(⋃ v, T v) ≤ c := by
      refine (mk_iUnion_le T).trans ((mul_le_mul' hf ?_).trans_eq (mul_eq_self hc))
      exact ciSup_le' fun v => (mk_le_aleph0 (α := ↥(F (v.image Subtype.val)))).trans hc
    exact (add_le_add hs hT).trans_eq (add_eq_self hc)
  let C (s : Set G) := ⋃ n : ℕ, step^[n] s
  refine ⟨C, ?_, fun s => Set.subset_iUnion (fun n => step^[n] s) 0, ?_, ?_⟩
  · intro s u hsu
    exact Set.iUnion_mono fun n => mono.iterate n hsu
  · intro s t ht
    have hmono : Monotone fun n : ℕ => step^[n] s := by
      apply monotone_nat_of_le_succ
      intro n
      rw [Function.iterate_succ_apply']
      exact grow _
    obtain ⟨n, hn⟩ := hmono.directed_le.exists_mem_subset_of_finset_subset_biUnion ht
    intro x hx
    apply Set.mem_iUnion.mpr
    refine ⟨n + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨t, hn, hx⟩)
  · intro s
    have hc : ℵ₀ ≤ max #s ℵ₀ := le_max_right _ _
    refine (mk_iUnion_le _).trans ((mul_le_mul' (mk_le_aleph0.trans hc) ?_).trans_eq
      (mul_eq_self hc))
    apply ciSup_le'
    intro n
    induction n with
    | zero => exact le_max_left _ _
    | succ n ih => rw [Function.iterate_succ_apply']; exact bound _ _ hc ih

-- Finite sets of second arguments witnessing membership in a cut.
private lemma witnesses (D : Subgroup G) [D.Normal] (u : Finset G) (x : G) :
    ∃ w : Finset G, ∀ A : Subgroup G, ↑w ⊆ (A : Set G) → x ∈ p.cut D u → x ∈ ⁅p.part u, A⁆ ⊔ D := by
  classical
  by_cases hx : x ∈ p.cut D u
  · obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup_of_normal_right.mp hx
    suffices ∃ w : Finset G, ∀ A : Subgroup G, ↑w ⊆ (A : Set G) → y ∈ ⁅p.part u, A⁆ by
      obtain ⟨w, hw⟩ := this
      exact ⟨w, fun A ha _ => mul_mem_sup (hw A ha) hz⟩
    clear hx
    rw [Subgroup.commutator_def] at hy
    induction hy using closure_induction with
    | mem y hy =>
      obtain ⟨g, hg, a, _, rfl⟩ := hy
      exact ⟨{a}, fun _ ha => commutator_mem_commutator hg (ha (by simp))⟩
    | one => exact ⟨∅, fun _ _ => one_mem _⟩
    | mul _ _ _ _ ih ik =>
      obtain ⟨v, hv⟩ := ih
      obtain ⟨w, hw⟩ := ik
      exact ⟨v ∪ w, fun A h => mul_mem (hv A fun _ hx => h (Finset.mem_union_left _ hx))
        (hw A fun _ hx => h (Finset.mem_union_right _ hx))⟩
    | inv _ _ ih =>
      obtain ⟨w, hw⟩ := ih
      exact ⟨w, fun A ha => inv_mem (hw A ha)⟩
  · exact ⟨∅, fun _ _ hx' => (hx hx').elim⟩

private lemma subgroup_of_closed (M : Finset G → Subgroup G) (hn : ∀ t, (M t).Normal)
    (hs : ∀ t : Finset G, (t : Set G) ⊆ M t) (s : Set G)
    (hc : ∀ t : Finset G, ↑t ⊆ s → ↑(M t) ⊆ s) :
    ∃ A : Subgroup G, A.Normal ∧ (A : Set G) = s := by
  classical
  let A : Subgroup G := {
    carrier := s
    one_mem' := hc ∅ (by simp) (one_mem _)
    inv_mem' := fun {x} hx => hc {x} (by simpa using hx) (inv_mem (hs _ (by simp)))
    mul_mem' := fun {x y} hx hy => hc {x, y} (by simp [Set.insert_subset_iff, hx, hy])
      (mul_mem (hs _ (by simp)) (hs _ (by simp))) }
  refine ⟨A, ⟨fun x hx g => ?_⟩, rfl⟩
  exact hc {x} (by simpa using (show x ∈ s from hx))
    (Normal.conj_mem x (hs _ (by simp)) g)

-- Finitary closure conditions for a normal subgroup that contains representatives
-- and on which the internal cuts are cofinal among the restrictions of all cuts.
private lemma closure_rules (h : IsLocallyNormal G) (X : Set G) (D : Subgroup G) [D.Normal] :
    ∃ F : Finset G → Finset G, ∀ s : Set G, (∀ t : Finset G, ↑t ⊆ s → ↑(F t) ⊆ s) →
      ∃ A : Subgroup G, A.Normal ∧ (A : Set G) = s ∧
        (∀ t : Finset G, ↑t ⊆ s → ∀ g : G, ∃ a ∈ s, g * a⁻¹ ∈ p.part t) ∧
        ∀ t : Finset G, ↑t ⊆ X → ∃ u : Finset G, ↑u ⊆ X ∩ s ∧ p.cut D u ⊓ A ≤ p.cut D t := by
  classical
  choose M hn hm hs using h
  choose r _ hr using fun t => p.representatives t Set.univ
  choose d hd hdet using fun t => p.detect X D (hm t)
  choose w hw using p.witnesses D
  let W (t : Finset G) := t.powerset.biUnion fun u => t.biUnion (w u)
  refine ⟨fun t => (hm t).toFinset ∪ r t ∪ d t ∪ W t, ?_⟩
  intro s hc
  have hc' (t : Finset G) (ht : ↑t ⊆ s) :
      ((M t : Set G) ⊆ s ∧ ↑(r t) ⊆ s) ∧ ↑(d t) ⊆ s ∧ ↑(W t) ⊆ s := by
    have ht' := hc t ht
    simp only [Finset.coe_union, Set.Finite.coe_toFinset, Set.union_subset_iff] at ht'
    exact ⟨ht'.1.1, ht'.1.2, ht'.2⟩
  obtain ⟨A, ha, he⟩ := subgroup_of_closed M hn hs s (fun t ht => (hc' t ht).1.1)
  refine ⟨A, ha, he, ?_, ?_⟩
  · intro t ht g
    obtain ⟨a, ha, hg⟩ := hr t g trivial
    exact ⟨a, (hc' t ht).1.2 ha, hg⟩
  intro t ht
  obtain ⟨v, hv, hrep⟩ := p.representatives t s
  let u := d v
  have hu : ↑u ⊆ s := (hc' v hv).2.1
  refine ⟨u, Set.subset_inter (hd v) hu, ?_⟩
  have hcomm : ⁅p.part u, A⁆ ≤ p.cut D t := by
    apply commutator_le.mpr
    intro b hb a ha
    obtain ⟨a', ha', hq⟩ := hrep a (he ▸ (show a ∈ (A : Set G) from ha))
    apply p.transfer (t := t) le_sup_left hq
    have hmem := commutator_le_right ⊤ (M v) (commutator_mem_commutator (mem_top b) (hs v ha'))
    exact hdet v _ hmem (mem_sup_left (commutator_mem_commutator hb (mem_top a'))) t ht
  intro x hx
  have hxs : x ∈ s := he ▸ (show x ∈ (A : Set G) from hx.2)
  have hsub : ↑(insert x u) ⊆ s := by simpa using Set.insert_subset hxs hu
  have hw' : ↑(w u x) ⊆ (A : Set G) := by
    rw [he]
    intro y hy
    apply (hc' _ hsub).2.2
    exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_powerset.mpr (Finset.subset_insert _ _),
      Finset.mem_biUnion.mpr ⟨x, Finset.mem_insert_self _ _, hy⟩⟩
  exact sup_le hcomm le_sup_right (hw u x A hw' hx.1)

private lemma sparse_uncountable (h : IsLocallyNormal G) {X : Set G} (hX : ℵ₀ < #X)
    (D : Subgroup G) [D.Normal]
    (ih : ∀ Y : Set G, #Y < #X → ∀ B : Subgroup G, B.Normal → p.Sparse Y B) :
    p.Sparse X D := by
  classical
  obtain ⟨lo, wf, ho⟩ := exists_ord_eq_type_lt X
  have : Infinite X := infinite_iff.mpr hX.le
  have : Nonempty X := Infinite.nonempty X
  obtain ⟨F, hrules⟩ := p.closure_rules h X D
  obtain ⟨C, hmono, hext, hclosed, hcard⟩ := hull F
  let H (i : X) := C (Subtype.val '' Set.Iic i)
  let Y (i : X) := X ∩ H i
  have hm : Monotone H := fun _ _ h => hmono (Set.image_mono (Set.Iic_subset_Iic.mpr h))
  have hy : Monotone Y := fun _ _ h _ hx => ⟨hx.1, hm h hx.2⟩
  have hsmall (i : X) : #(Y i) < #X := by
    refine (mk_le_mk_of_subset (Set.inter_subset_right (s := X) (t := H i))).trans_lt ?_
    exact (hcard _).trans_lt (max_lt (mk_image_le.trans_lt (mk_Iic_lt i ho hX.le)) hX)
  let B (i : X) := ⋃ j : Set.Iio i, H j.val
  let A (i : X) := Subgroup.closure (B i)
  have before (i : X) : (A i).Normal ∧ (A i = ⊥ ∨ ∀ t : Finset G, ↑t ⊆ Y i →
      ∃ j < i, ∃ u : Finset G, ↑u ⊆ Y j ∧ ↑u ⊆ Y i ∧ p.cut D u ⊓ A i ≤ p.cut D t) := by
    cases isEmpty_or_nonempty (Set.Iio i) with
    | inl he =>
      have hempty : B i = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ hx =>
        isEmptyElim (Set.mem_iUnion.mp hx).choose
      have hb : A i = ⊥ := by rw [show A i = closure (B i) from rfl, hempty, closure_empty]
      exact ⟨hb.symm ▸ normal_bot, Or.inl hb⟩
    | inr hn =>
      have hdir : Monotone fun j : Set.Iio i => H j.val := fun _ _ le => hm le
      have hsub (t : Finset G) (ht : ↑t ⊆ B i) : ∃ j : Set.Iio i, ↑t ⊆ H j.val :=
        hdir.directed_le.exists_mem_subset_of_finset_subset_biUnion ht
      have hb : ∀ t : Finset G, ↑t ⊆ B i → ↑(F t) ⊆ B i := by
        intro t ht
        obtain ⟨j, hj⟩ := hsub t ht
        exact (hclosed _ t hj).trans (Set.subset_iUnion (fun k : Set.Iio i => H k.val) j)
      obtain ⟨P, hp, he, _, hsep⟩ := hrules _ hb
      have heq : A i = P := by unfold A; rw [← he, closure_eq]
      rw [heq]
      refine ⟨hp, Or.inr ?_⟩
      intro t ht
      obtain ⟨u, hu, hle⟩ := hsep t (ht.trans Set.inter_subset_left)
      obtain ⟨j, hj⟩ := hsub u (hu.trans Set.inter_subset_right)
      have hu' : ↑u ⊆ Y j.val := Set.subset_inter (hu.trans Set.inter_subset_left) hj
      exact ⟨j.val, j.property, u, hu', hu'.trans (hy j.property.le), hle⟩
  have hn (i : X) := (before i).1
  refine p.glue h D Y A hn (fun _ => Set.inter_subset_left) ?_ ?_ (fun i => (before i).2)
    fun i => ih _ (hsmall i) _ (by infer_instance)
  · intro t ht
    apply hy.directed_le.exists_mem_subset_of_finset_subset_biUnion
    intro x hx
    let i : X := ⟨x, ht hx⟩
    exact Set.mem_iUnion.mpr ⟨i, ht hx, hext _ ⟨i, Set.mem_Iic.mpr le_rfl, rfl⟩⟩
  · intro i t ht g
    obtain ⟨_, _, _, hr, _⟩ := hrules (H i) (hclosed _)
    obtain ⟨a, ha, hg⟩ := hr t (ht.trans Set.inter_subset_right) g
    refine ⟨a, hg, Set.finite_empty.subset ?_⟩
    rintro j ⟨hij, hj⟩
    exact (hj (subset_closure (show a ∈ B j from Set.mem_iUnion.mpr ⟨⟨i, hij⟩, ha⟩))).elim

private lemma sparse (h : IsLocallyNormal G) (X : Set G) (D : Subgroup G) [D.Normal] :
    p.Sparse X D := by
  induction X using (InvImage.wf (fun X : Set G => #X) wellFounded_lt).induction generalizing D with
  | h X ih =>
    rcases le_or_gt (#X) ℵ₀ with hc | hc
    · exact p.sparse_countable h (le_aleph0_iff_set_countable.mp hc) D
    · exact p.sparse_uncountable h hc D fun Y hY B hn => ih Y hY B

private lemma embed (hs : p.Sparse Set.univ (center G)) :
    ∃ (ι : Type) (H : ι → Type) (_ : ∀ i, Group (H i)) (_ : ∀ i, Finite (H i))
      (f : G ⧸ upperCentralSeries G 2 →* ((i : ι) → H i)),
      Function.Injective f ∧ ∀ x, {i | f x i ≠ 1}.Finite := by
  obtain ⟨S, hS, hfin, hsep⟩ := hs
  have hN : ∀ i : S, i.val.Normal := fun i => (hS _ i.property).1
  let R (i : S) := upperCentralSeriesStep i.val
  have hR : ∀ i, (R i).Normal := by
    intro i
    unfold R
    rw [upperCentralSeriesStep_eq_comap_center]
    infer_instance
  have hle (i : S) : upperCentralSeries G 2 ≤ R i := by
    intro x hx y
    apply (hS _ i.property).2.1
    rw [← upperCentralSeries_one]
    exact mem_upperCentralSeries_succ_iff.mp hx y
  let q (i : S) := QuotientGroup.mk' (R i)
  let f (i : S) := QuotientGroup.lift (upperCentralSeries G 2) (q i)
    (fun x hx => (QuotientGroup.eq_one_iff x).mpr (hle i hx))
  refine ⟨S, fun i => G ⧸ R i, fun _ => inferInstance, ?_, MonoidHom.pi f, ?_, ?_⟩
  · intro i
    obtain ⟨t, _, ht⟩ := (hS _ i.property).2.2
    have : (R i).FiniteIndex := finiteIndex_of_le (H := p.part t) fun _ hx y =>
      ht (mem_sup_left (commutator_mem_commutator hx (mem_top y)))
    infer_instance
  · rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro z hz
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ z
    apply (QuotientGroup.eq_one_iff x).mpr
    rw [mem_upperCentralSeries_succ_iff, upperCentralSeries_one]
    intro y
    have hall (N) (hn : N ∈ S) : ⁅x, y⁆ ∈ N := by
      have hx : x ∈ R ⟨N, hn⟩ := (QuotientGroup.eq_one_iff x).mp
        (congrFun (MonoidHom.mem_ker.mp hz) ⟨N, hn⟩)
      exact hx y
    rw [mem_center_iff]
    intro a
    have hp : p.part {a} ≤ p.U a := iInf₂_le a (by simp)
    have hc : p.cut (center G) {a} ≤ centralizer {a} :=
      sup_le ((commutator_le_left _ _).trans (hp.trans (p.centralizes a)))
        (center_le_centralizer _)
    exact mem_centralizer_iff.mp (hc (hsep _ hall _ (Set.subset_univ _))) a rfl
  · intro z
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ z
    refine ((hfin x).preimage (f := fun i : S => i.val) Subtype.val_injective.injOn).subset ?_
    intro i hi
    refine ⟨i.property, ?_⟩
    by_contra! hall
    exact hi ((QuotientGroup.eq_one_iff x).mpr (show x ∈ R i from hall))

end Tests

/--
Let $G$ be a group in `Type` in which every finite set is contained in some finite normal
subgroup. Write $Q = G/\zeta_2(G)$, where $\zeta_2(G)$ is the inverse image of the centre of
$G/Z(G)$ under the quotient map by the centre $Z(G)$. There is an injective homomorphism
$Q \to \prod_{i \in I} H_i$ with finite groups $H_i$ such that each image tuple differs from
the identity tuple at only finitely many indices. The index set $I$ and the groups $H_i$ are in
`Type`.

Sources:
- E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
  Notebook, 21st issue (2026), Archive of Solved Problems, Problem 1.9 (Yu. M. Gorchakov)
  (not read; unverified).
- Yu. M. Gorchakov, Subgroups of direct products, Algebra and Logic 15 (1976), 386-390
  (not read; unverified).
-/
public theorem locallyNormalModSecondCentreEmbedsInDirectProduct_holds :
    locallyNormalModSecondCentreEmbedsInDirectProduct := by
  intro G _ h
  obtain ⟨p⟩ := exists_tests h
  exact p.embed (p.sparse h Set.univ (center G))

end MathlibExt.GroupTheory.LocallyNormalSecondCentreQuotientKourovka1Problem9Wanted
