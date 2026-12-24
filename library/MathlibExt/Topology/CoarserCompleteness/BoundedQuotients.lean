/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.CoarserCompleteness.Basis
public import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Int.Interval
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Abel

/-!
# Open subgroups inside a closed subgroup

Suppose some positive multiple is covered at every scale, but the whole group is not totally
bounded. Reduce modulo suitable multiples and select a sequence whose image generates a
discrete subgroup in each quotient. In the closure of the generated subgroup, the kernels
are open, have compact intersection, and one has countably infinite index.
-/

open Filter Topology Set
open scoped Pointwise

namespace CoarserCompleteness

variable {G : Type*} [AddCommGroup G]

private def mult (G : Type*) [AddCommGroup G] (n : ℕ) : AddSubgroup G :=
  (AddMonoidHom.mk' (fun x : G => (n : ℤ) • x) (smul_add _)).range

private lemma refine_cover {S A B C : Set G} (h : Covered S (A + B)) (hb : Covered B C) :
    Covered S (A + C) := by
  obtain ⟨F, hf, h⟩ := h
  obtain ⟨E, he, hb⟩ := hb
  refine ⟨F + E, hf.add he, h.trans ?_⟩
  have inc := add_subset_add (Subset.rfl (s := F)) (add_subset_add (Subset.rfl (s := A)) hb)
  rwa [← add_assoc F A (E + C), add_add_add_comm F A E C] at inc

section Scales

variable [TopologicalSpace G] [IsTopologicalAddGroup G]

private lemma cover_closure {S B : Set G} (h : ∀ U ∈ 𝓝 0, Covered S (U + B)) :
    ∀ U ∈ 𝓝 0, Covered (closure S) (U + B) := by
  intro U hu
  obtain ⟨V, hv, _, hn, hs⟩ := exists_closed_nhds_zero_neg_eq_add_subset hu
  obtain ⟨F, hf, hF⟩ := h V hv
  refine ⟨F, hf, fun x hx => ?_⟩
  obtain ⟨y, hy, e⟩ := mem_closure_iff_nhds_zero.mp hx V hv
  obtain ⟨f, hf, z, hz, he⟩ := Set.mem_add.mp (hF hy)
  obtain ⟨v, hv, b, hb, rfl⟩ := Set.mem_add.mp hz
  have hd : x - y ∈ V := by rw [← neg_sub y x]; exact hn ▸ neg_mem_neg.mpr e
  refine Set.mem_add.mpr ⟨f, hf, v + (x - y) + b, add_mem_add (hs (add_mem_add hv hd)) hb, ?_⟩
  rw [← he]
  abel

private lemma scales
    (bounded : ∀ U ∈ 𝓝 (0 : G), ∃ n : ℕ, 0 < n ∧ Covered (mult G n) U) :
    ∃ (m : ℕ → ℕ) (P : ℕ → AddSubgroup G) (V : ℕ → Set G),
      (∀ k, 0 < m k) ∧ (∀ k, IsClosed (P k : Set G)) ∧ (∀ k, mult G (m k) ≤ P k) ∧
      (∀ U ∈ 𝓝 (0 : G), ∀ᶠ k in atTop, Covered (P k) U) ∧ (∀ k, V k ∈ 𝓝 0) ∧
      ∀ k, ∀ a : ℤ, 0 < a → a < m k →
        ¬ Covered (range fun x : G => a • x) ((V k + (P k : Set G)) - (V k + (P k : Set G))) := by
  classical
  let B (k : ℕ) := mult G k.factorial
  have hb (U : Set G) (hu : U ∈ 𝓝 0) : ∀ᶠ k in atTop, Covered (B k) U := by
    obtain ⟨n, hn, F, hf, hF⟩ := bounded U hu
    filter_upwards [eventually_ge_atTop n] with k hk
    refine ⟨F, hf, Subset.trans ?_ hF⟩
    rintro _ ⟨x, rfl⟩
    obtain ⟨d, hd⟩ := Nat.dvd_factorial hn hk
    refine ⟨(d : ℤ) • x, ?_⟩
    change (n : ℤ) • (d : ℤ) • x = (k.factorial : ℤ) • x
    rw [hd, Nat.cast_mul, mul_smul]
  let good (k n : ℕ) := 0 < n ∧ ∀ U ∈ 𝓝 (0 : G), Covered (mult G n) (U + (B k : Set G))
  have ex (k) : ∃ n, good k n := by
    refine ⟨k.factorial, Nat.factorial_pos k, fun U hu => ?_⟩
    exact ⟨{0}, finite_singleton _, (subset_add_right _ (mem_of_mem_nhds hu)).trans
      (subset_add_right _ (mem_singleton _))⟩
  let m (k) := Nat.find (ex k)
  let P (k) := (mult G (m k)).topologicalClosure
  have hm (k) : good k (m k) := Nat.find_spec (ex k)
  have hp (k) (U : Set G) (hu : U ∈ 𝓝 0) : Covered (P k) (U + (B k : Set G)) :=
    cover_closure (S := (mult G (m k) : Set G)) (hm k).2 U hu
  have small (U : Set G) (hu : U ∈ 𝓝 0) : ∀ᶠ k in atTop, Covered (P k) U := by
    obtain ⟨W, hw, _, _, hs⟩ := exists_closed_nhds_zero_neg_eq_add_subset hu
    filter_upwards [hb W hw] with k hk
    obtain ⟨F, hf, hF⟩ := refine_cover (hp k W hw) hk
    exact ⟨F, hf, hF.trans (add_subset_add Subset.rfl hs)⟩
  have fail (k) (a : ℤ) (ha : a ∈ Ioo 0 (m k : ℤ)) :
      ∃ U ∈ 𝓝 (0 : G), ¬ Covered (range fun x : G => a • x) (U + (P k : Set G)) := by
    by_contra! full
    have lt : a.toNat < m k := by obtain ⟨_, _⟩ := ha; omega
    apply lt.not_ge
    apply Nat.find_min' (ex k)
    have pos := ha.1
    refine ⟨by omega, fun U hu => ?_⟩
    obtain ⟨W, hw, _, _, hs⟩ := exists_closed_nhds_zero_neg_eq_add_subset hu
    obtain ⟨F, hf, hF⟩ := refine_cover (full W hw) (hp k W hw)
    rw [← add_assoc W W (B k : Set G)] at hF
    change Covered (range fun x : G => (a.toNat : ℤ) • x) _
    rw [Int.toNat_of_nonneg pos.le]
    exact ⟨F, hf, hF.trans (add_subset_add Subset.rfl (add_subset_add hs Subset.rfl))⟩
  have joint (k) : ∃ U ∈ 𝓝 (0 : G), ∀ a ∈ Ioo 0 (m k : ℤ),
      ¬ Covered (range fun x : G => a • x) ((U + (P k : Set G)) - (U + (P k : Set G))) := by
    choose O ho bad using fail k
    let A := ⋂ a, ⋂ ha : a ∈ Ioo 0 (m k : ℤ), O a ha
    have ah : A ∈ 𝓝 0 := by
      have h : ∀ᶠ x in 𝓝 (0 : G), ∀ a : Ioo 0 (m k : ℤ), x ∈ O a a.property :=
        eventually_all.mpr fun a => ho a a.property
      exact mem_of_superset h fun x hx => mem_iInter₂.mpr fun a ha => hx ⟨a, ha⟩
    obtain ⟨U, hu, _, hn, hs⟩ := exists_closed_nhds_zero_neg_eq_add_subset ah
    refine ⟨U, hu, fun a ha => ?_⟩
    rintro ⟨F, hf, hF⟩
    apply bad a ha
    refine ⟨F, hf, hF.trans (add_subset_add Subset.rfl ?_)⟩
    rintro _ ⟨_, ⟨u, h1, p, h2, rfl⟩, _, ⟨v, h3, q, h4, rfl⟩, rfl⟩
    have d : u - v ∈ A := by
      rw [sub_eq_add_neg]
      exact hs (add_mem_add h1 (hn ▸ neg_mem_neg.mpr h3))
    exact ⟨u - v, mem_iInter₂.mp d a ha, p - q, (P k).sub_mem h2 h4, sub_add_sub_comm _ _ _ _⟩
  choose V hv hh using joint
  exact ⟨m, P, V, fun k => (hm k).1, fun k => AddSubgroup.isClosed_topologicalClosure _,
    fun k => AddSubgroup.le_topologicalClosure _, small, hv, fun k a ha h => hh k a ⟨ha, h⟩⟩

end Scales

private def Tests (x : ℕ → G) (k m : ℕ) (P : AddSubgroup G) (V : Set G) : Prop :=
  ∀ n ≥ k, ∀ a ∈ Ioo 0 (m : ℤ), ∀ c : ℕ → ℤ, (∀ i < n, c i ∈ Ico 0 (m : ℤ)) →
    (∑ i ∈ Finset.range n, c i • x i) + a • x n ∉ V + (P : Set G)

private lemma sequence (m : ℕ → ℕ) (P : ℕ → AddSubgroup G) (V : ℕ → Set G)
    (h : ∀ k, ∀ a : ℤ, 0 < a → a < m k →
      ¬ Covered (range fun x : G => a • x) ((V k + (P k : Set G)) - (V k + (P k : Set G)))) :
    ∃ x : ℕ → G, ∀ k, Tests x k (m k) (P k) (V k) := by
  let J (n : ℕ) := ⋃ k ∈ Iic n, (fun a => (k, a)) '' Ioo 0 (m k : ℤ)
  have fin (n) : (J n).Finite := (finite_Iic n).biUnion fun k _ => (finite_Ioo _ _).image _
  obtain ⟨x, hx⟩ := avoid_sequence J fin Prod.snd (fun j => V j.1 + (P j.1 : Set G))
    (fun j _ => Ico 0 (m j.1 : ℤ)) (fun _ _ => finite_Ico _ _) (by
      intro n j hj
      obtain ⟨k, _, a, ha, rfl⟩ := mem_iUnion₂.mp hj
      exact h k a ha.1 ha.2)
  exact ⟨x, fun k n hn a ha => hx n (k,a) (mem_iUnion₂.mpr ⟨k, hn, a, ha, rfl⟩)⟩

private abbrev Vec := ℕ →₀ ℤ

private noncomputable def sums (x : ℕ → G) : AddSubgroup G :=
  (Finsupp.linearCombination ℤ x).toAddMonoidHom.range

private lemma term_mem (x : ℕ → G) (i) : x i ∈ sums x := by
  refine ⟨Finsupp.single i 1, ?_⟩
  change Finsupp.linearCombination ℤ x _ = _
  rw [Finsupp.linearCombination_single, one_smul]

private lemma residues {x : ℕ → G} {k m : ℕ} {P : AddSubgroup G} {V : Set G}
    (hm : 0 < m) (hp : mult G m ≤ P) (ht : Tests x k m P V) :
    ∃ F : Set G, F.Finite ∧ ∀ y ∈ sums x, y ∈ V → ∃ f ∈ F, y - f ∈ P := by
  let b := Ico 0 (m : ℤ)
  let A (n : ℕ) := {y | ∃ c : ℕ → ℤ, (∀ i < n, c i ∈ b) ∧ ∑ i ∈ Finset.range n, c i • x i = y}
  let F := ⋃ n ∈ Iic k, A n
  have fin : F.Finite := (finite_Iic k).biUnion fun n _ =>
    finite_sums x (fun _ => b) (fun _ => finite_Ico _ _) n
  refine ⟨F, fin, ?_⟩
  rintro _ ⟨c, rfl⟩ hy
  change Finsupp.linearCombination ℤ x c ∈ V at hy
  change ∃ f ∈ F, Finsupp.linearCombination ℤ x c - f ∈ P
  let n := c.support.sup id + 1
  have sub : c.support ⊆ Finset.range n := fun i hi => Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset c sub _ (by simp)] at hy ⊢
  let d (i : ℕ) := c i % (m : ℤ)
  have pos : (0 : ℤ) < m := by omega
  have hd (i) : d i ∈ b := ⟨Int.emod_nonneg _ pos.ne', Int.emod_lt_of_pos _ pos⟩
  have diff : (∑ i ∈ Finset.range n, c i • x i) - (∑ i ∈ Finset.range n, d i • x i) ∈ P := by
    rw [← Finset.sum_sub_distrib]
    apply P.sum_mem
    intro i _
    apply hp
    refine ⟨(c i / (m : ℤ)) • x i, ?_⟩
    change (m : ℤ) • (c i / (m : ℤ)) • x i = _
    rw [← mul_smul, ← sub_smul, eq_sub_iff_add_eq.mpr
      ((add_comm _ _).trans (Int.emod_add_mul_ediv (c i) m))]
  have reduce (r : ℕ) (hr : ∑ i ∈ Finset.range r, d i • x i ∈ V + (P : Set G)) :
      ∑ i ∈ Finset.range r, d i • x i ∈ F := by
    induction r with
    | zero => exact mem_iUnion₂.mpr ⟨0, Nat.zero_le _, d, fun i _ => hd i, rfl⟩
    | succ r ih =>
      by_cases h : r < k
      · exact mem_iUnion₂.mpr ⟨r+1, h, d, fun i _ => hd i, rfl⟩
      rw [Finset.sum_range_succ] at hr ⊢
      have hz : d r = 0 := by
        by_contra hn
        exact ht r (le_of_not_gt h) (d r) ⟨lt_of_le_of_ne (hd r).1 (Ne.symm hn), (hd r).2⟩
          d (fun i _ => hd i) hr
      rw [hz, zero_smul, add_zero] at hr ⊢
      exact ih hr
  refine ⟨_, reduce n ?_, diff⟩
  exact Set.mem_add.mpr ⟨_, hy, _, P.sub_mem_comm_iff.mp diff, add_sub_cancel _ _⟩

section Kernels

variable [TopologicalSpace G] [IsTopologicalAddGroup G]

private lemma open_kernel {x : ℕ → G} {k m : ℕ} {P : AddSubgroup G} {V : Set G}
    (hm : 0 < m) (hp : mult G m ≤ P) (hc : IsClosed (P : Set G)) (hv : V ∈ 𝓝 0)
    (ht : Tests x k m P V) :
    let H := (sums x).topologicalClosure
    IsOpen (P.comap H.subtype : Set H) := by
  obtain ⟨F, hf, h⟩ := residues hm hp ht
  let A := interior V ∩ ⋂ f ∈ F \ (P : Set G), {y : G | y - f ∈ P}ᶜ
  have op : IsOpen A := isOpen_interior.inter ((hf.sdiff).isOpen_biInter fun f _ =>
    (hc.preimage (continuous_id.sub continuous_const)).isOpen_compl)
  have az : 0 ∈ A := by
    refine ⟨mem_interior_iff_mem_nhds.mpr hv, mem_iInter₂.mpr fun f hf => ?_⟩
    change ¬ (0 : G) - f ∈ P
    rw [zero_sub, P.neg_mem_iff]
    exact hf.2
  have sub (y) (hy : y ∈ A) (hs : y ∈ sums x) : y ∈ P := by
    obtain ⟨f, hf, he⟩ := h y hs (interior_subset hy.1)
    by_cases hf' : f ∈ P
    · simpa using P.add_mem he hf'
    · exact False.elim (mem_iInter₂.mp hy.2 f ⟨hf, hf'⟩ he)
  let H := (sums x).topologicalClosure
  apply AddSubgroup.isOpen_of_mem_nhds (g := (0 : H))
  apply mem_of_superset ((op.preimage continuous_subtype_val).mem_nhds az)
  intro y hy
  change (y : G) ∈ P
  by_contra hn
  have hcl : (y : G) ∈ closure (sums x : Set G) := y.property
  obtain ⟨w, ⟨hw, hn⟩, hs⟩ := mem_closure_iff.mp hcl _ (op.inter hc.isOpen_compl) ⟨hy, hn⟩
  exact hn (sub w hw hs)

private lemma countable_quotient (x : ℕ → G) (W : AddSubgroup (sums x).topologicalClosure)
    (hw : IsOpen (W : Set (sums x).topologicalClosure)) :
    Countable ((sums x).topologicalClosure ⧸ W) := by
  let H := (sums x).topologicalClosure
  let f (c : Vec) : H := ⟨Finsupp.linearCombination ℤ x c, (sums x).le_topologicalClosure ⟨c, rfl⟩⟩
  let q : H → H ⧸ W := QuotientAddGroup.mk
  have : DiscreteTopology (H ⧸ W) := QuotientAddGroup.discreteTopology hw
  apply Function.Surjective.countable (f := fun c => q (f c))
  intro y
  obtain ⟨z, hz⟩ := QuotientAddGroup.mk'_surjective W y
  have op : IsOpen (q ⁻¹' {y}) := (isOpen_discrete _).preimage QuotientAddGroup.continuous_mk
  obtain ⟨O, ho, e⟩ := isOpen_induced_iff.mp op
  have hz' : (z : G) ∈ O := show z ∈ Subtype.val ⁻¹' O from e.symm ▸ (show z ∈ q ⁻¹' {y} from hz)
  have hcl : (z : G) ∈ closure (sums x : Set G) := z.property
  obtain ⟨_, hw, c, rfl⟩ := mem_closure_iff.mp hcl _ ho hz'
  exact ⟨c, show f c ∈ q ⁻¹' {y} from e ▸ (show f c ∈ Subtype.val ⁻¹' O from hw)⟩

private lemma infinite_quotient {x : ℕ → G} {k m : ℕ} {P : AddSubgroup G} {V : Set G}
    (hm : 1 < m) (hp : mult G m ≤ P) (hv : V ∈ 𝓝 0) (ht : Tests x k m P V) :
    let H := (sums x).topologicalClosure
    Infinite (H ⧸ P.comap H.subtype) := by
  let H := (sums x).topologicalClosure
  let W := P.comap H.subtype
  let t (i : ℕ) : H := ⟨x (k+i), (sums x).le_topologicalClosure (term_mem x _)⟩
  let q (i : ℕ) : H ⧸ W := QuotientAddGroup.mk (t i)
  have ne (i j : ℕ) (hij : i < j) : q j ≠ q i := by
    intro e
    have he : x (k+j) - x (k+i) ∈ P :=
      show t j - t i ∈ W from QuotientAddGroup.eq_iff_sub_mem.mp e
    let c (l : ℕ) : ℤ := if l = k+i then (m : ℤ) - 1 else 0
    have hsum : ∑ l ∈ Finset.range (k+j), c l • x l = ((m : ℤ) - 1) • x (k+i) := by
      simp [c, ite_smul, hij]
    apply ht (k+j) (by omega) 1 ⟨by norm_num, by omega⟩ c (by
      intro l _
      simp only [c, mem_Ico]
      split <;> omega)
    rw [hsum, sub_smul, one_smul, one_smul]
    apply subset_add_right _ (mem_of_mem_nhds hv)
    have hmul : (m : ℤ) • x (k+i) ∈ P := hp ⟨x (k+i), rfl⟩
    rw [sub_add_eq_add_sub, add_sub_assoc]
    exact P.add_mem hmul he
  apply Infinite.of_injective q
  intro i j e
  exact le_antisymm (not_lt.mp fun h => ne _ _ h e) (not_lt.mp fun h => ne _ _ h e.symm)

end Kernels

section Complete

variable [UniformSpace G] [IsUniformAddGroup G] [CompleteSpace G]

private lemma core (H : AddSubgroup G) (hc : IsClosed (H : Set G)) (P : ℕ → AddSubgroup G)
    (op : ∀ k, IsOpen ((P k).comap H.subtype : Set H))
    (small : ∀ U ∈ 𝓝 (0 : G), ∀ᶠ k in atTop, Covered (P k) U) :
    let K := ⨅ k, (P k).comap H.subtype
    CompactSpace K ∧ ∀ O : Set H, IsOpen O → (K : Set H) ⊆ O →
      ∃ W : AddSubgroup H, IsOpen (W : Set H) ∧ K ≤ W ∧ (W : Set H) ⊆ O := by
  let W (k) := (P k).comap H.subtype
  let K := ⨅ k, W k
  have cl (k) : IsClosed (W k : Set H) := (W k).isClosed_of_isOpen (op k)
  have : CompleteSpace H := IsClosed.completeSpace_coe (s := (H : Set G))
  have tb (S : Set H) (h : ∀ k, ∃ F : Set G, F.Finite ∧ Subtype.val '' S ⊆ F ∪ (P k : Set G)) :
      TotallyBounded S := by
    apply (totallyBounded_image_iff isUniformEmbedding_subtype_val.isUniformInducing).mp
    apply totallyBounded_iff_covered.mpr
    intro U hu
    obtain ⟨k, A, ha, hA⟩ := (small U hu).exists
    obtain ⟨F, hf, hF⟩ := h k
    refine ⟨F ∪ A, hf.union ha, hF.trans (union_subset ?_ ?_)⟩
    · exact subset_union_left.trans (subset_add_left _ (mem_of_mem_nhds hu))
    · exact hA.trans (add_subset_add subset_union_right Subset.rfl)
  constructor
  · apply isCompact_iff_compactSpace.mp
    have hk : IsClosed (K : Set H) := by
      simp only [K, AddSubgroup.coe_iInf]
      exact isClosed_iInter cl
    refine isCompact_iff_totallyBounded_isComplete.mpr ⟨tb _ ?_, hk.isComplete⟩
    intro k
    refine ⟨∅, finite_empty, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact Or.inr (show y ∈ W k from iInf_le W k hy)
  intro O ho sub
  let L (n : ℕ) := ⨅ k ∈ Iic n, W k
  have hl (n) : IsOpen (L n : Set H) := by
    simp only [L, AddSubgroup.coe_iInf]
    exact (finite_Iic n).isOpen_biInter fun i _ => op i
  have le (n) : K ≤ L n := le_iInf fun i => le_iInf fun _ => iInf_le W i
  by_contra bad
  have ex (n) : ∃ y : H, y ∈ L n ∧ y ∉ O := Set.not_subset.mp fun h => bad ⟨_, hl n, le n, h⟩
  choose y hy hn using ex
  have ht : TotallyBounded (range y) := by
    apply tb
    intro k
    refine ⟨(fun i => (y i : G)) '' Iio k, (finite_Iio k).image _, ?_⟩
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rcases lt_or_ge i k with h | h
    · exact Or.inl ⟨i, h, rfl⟩
    · exact Or.inr (show y i ∈ W k from AddSubgroup.mem_iInf.mp
        (AddSubgroup.mem_iInf.mp (hy i) k) h)
  have hcp := isCompact_iff_totallyBounded_isComplete.mpr ⟨ht.closure, isClosed_closure.isComplete⟩
  obtain ⟨z, _, hz⟩ := hcp.exists_clusterPt (f := map y atTop)
    (le_principal_iff.mpr (eventually_map.mpr (Eventually.of_forall fun i =>
      subset_closure (mem_range_self i))))
  have hzK : z ∈ K := by
    apply AddSubgroup.mem_iInf.mpr
    intro k
    apply isClosed_iff_clusterPt.mp (cl k) z
    apply hz.mono
    rw [le_principal_iff, mem_map]
    filter_upwards [eventually_ge_atTop k] with i hi
    exact AddSubgroup.mem_iInf.mp (AddSubgroup.mem_iInf.mp (hy i) k) hi
  have hzO : z ∈ Oᶜ := isClosed_iff_clusterPt.mp ho.isClosed_compl z
    (hz.mono (le_principal_iff.mpr (eventually_map.mpr (Eventually.of_forall hn))))
  exact hzO (sub hzK)

/-- In a complete, non-totally-bounded abelian group with a finitely covered positive multiple
at each scale, some closed subgroup has an open subgroup of countably infinite index. It also
has a compact subgroup with a neighborhood basis of open subgroups. -/
public theorem closed_subgroup_with_core
    (bounded : ∀ U ∈ 𝓝 (0 : G), ∃ n : ℕ, 0 < n ∧ Covered (range fun x : G => (n : ℤ) • x) U)
    (ne : ¬ TotallyBounded (univ : Set G)) :
    ∃ H : AddSubgroup G, IsClosed (H : Set G) ∧
      (∃ W : AddSubgroup H, IsOpen (W : Set H) ∧ Countable (H ⧸ W) ∧ Infinite (H ⧸ W)) ∧
      ∃ K : AddSubgroup H, CompactSpace K ∧ ∀ O : Set H, IsOpen O → (K : Set H) ⊆ O →
        ∃ W : AddSubgroup H, IsOpen (W : Set H) ∧ K ≤ W ∧ (W : Set H) ⊆ O := by
  obtain ⟨m, P, V, pos, cl, hp, small, hv, fail⟩ := scales (G := G) bounded
  obtain ⟨x, hx⟩ := sequence m P V fail
  let H := (sums x).topologicalClosure
  have hc : IsClosed (H : Set G) := AddSubgroup.isClosed_topologicalClosure _
  have op (k) := open_kernel (pos k) (hp k) (cl k) (hv k) (hx k)
  obtain ⟨k, hk⟩ : ∃ k, 1 < m k := by
    by_contra! hall
    apply ne
    apply totallyBounded_iff_covered.mpr
    intro U hu
    obtain ⟨k, F, hf, hF⟩ := (small U hu).exists
    have e : m k = 1 := le_antisymm (hall k) (pos k)
    refine ⟨F, hf, fun y _ => hF (hp k ⟨y, ?_⟩)⟩
    change (m k : ℤ) • y = y
    rw [e, Nat.cast_one, one_smul]
  exact ⟨H, hc, ⟨_, op k, countable_quotient x _ (op k),
    infinite_quotient hk (hp k) (hv k) (hx k)⟩, _, core H hc P op small⟩

end Complete

end CoarserCompleteness
