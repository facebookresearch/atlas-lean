/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.VietorisCountableNoncompact.CompactGroup
import MathlibExt.Topology.VietorisCountableNoncompact.Normalizer
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Counting noncompact closed subgroups

If a noncompact subgroup admits arbitrarily good approximations by proper closed subgroups,
we can thicken a sequence of the approximations by small normal subgroups. Intersections of
the resulting subgroups would realize every pattern of containment, contradicting countability
of profiles. Thus countably many open tests detect all proper closed subgroups of each member.
-/

open Set Filter Topology Pointwise
open MathlibExt.Topology.VietorisSigmaCompactNoncompactSubgroupsKourovka8Problem63Wanted

namespace VietorisSubgroups

attribute [local instance] vietorisTopology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

private abbrev Kernel (G : Type) [Group G] [TopologicalSpace G] :=
  {N : Subgroup G // N.Normal ∧ ∃ V : ℕ → Set G, Antitone V ∧
    (∀ n, IsCompact (V n) ∧ V n ∈ 𝓝 (1 : G)) ∧ (N : Set G) = ⋂ n, V n}

omit [IsTopologicalGroup G] in
private theorem kernel_compact (N : Kernel G) : IsCompact (N.val : Set G) := by
  obtain ⟨V, -, hv, he⟩ := N.property.2
  rw [he]
  exact (hv 0).1.of_isClosed_subset (isClosed_iInter fun n ↦ (hv n).1.isClosed)
    (iInter_subset _ 0)

private theorem realize (H : Space G) (hn : ¬ IsCompact (H.1 : Set G))
    (N : ℕ → Kernel G) (B : ℕ → Space G) (ha : Antitone fun i ↦ (N i).val)
    (hle : ∀ i, (N (i + 1)).val ≤ (B i).1)
    (hcov : ∀ i, (H.1 : Set G) ⊆ ((H.1 ⊓ (B i).1 : Subgroup G) : Set G) * (N i).val)
    (hmiss : ∀ i, ∃ x ∈ H.1, x ∈ (N i).val ∧ x ∉ (B i).1) (S : Set ℕ) :
    ∃ J : Space G, ¬ IsCompact (J.1 : Set G) ∧ {i | J.1 ≤ (B i).1} = S := by
  let J := H.1 ⊓ ⨅ i ∈ S, (B i).1
  have hc : IsClosed (J : Set G) := by
    simp only [J, Subgroup.coe_inf, Subgroup.coe_iInf]
    exact H.2.inter (isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ (B i).2)
  -- Adjust the coset representative one constraint at a time, then use compactness.
  have meet (k : ℕ) (x : G) (hx : x ∈ H.1) (he : ∀ i ∈ S, i < k → x ∈ (B i).1) :
      ∃ y ∈ J, x⁻¹ * y ∈ (N k).val := by
    have fin (m : ℕ) : ∃ y ∈ H.1, x⁻¹ * y ∈ (N k).val ∧
        ∀ i ∈ S, i < m → y ∈ (B i).1 := by
      induction m with
      | zero => exact ⟨x, hx, by simp, fun _ _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩
      | succ m ih =>
        by_cases hmk : m < k
        · exact ⟨x, hx, by simp, fun i hi hil ↦ he i hi (lt_of_lt_of_le hil hmk)⟩
        obtain ⟨y, hy, hxy, hyb⟩ := ih
        obtain ⟨z, hz, v, hv, rfl⟩ := hcov m hy
        have hz' : z * v * v⁻¹ = z := mul_inv_cancel_right z v
        refine ⟨z, hz.1, ?_, ?_⟩
        · have := (N k).val.mul_mem hxy ((N k).val.inv_mem (ha (not_lt.mp hmk) hv))
          rwa [mul_assoc, hz'] at this
        intro i hi hil
        rcases Nat.lt_succ_iff_lt_or_eq.mp hil with hlt | rfl
        · have hv' := hle i (ha hlt hv)
          exact hz' ▸ (B i).1.mul_mem (hyb i hi hlt) ((B i).1.inv_mem hv')
        · exact hz.2
    let A : ℕ → Set G := fun i ↦ {y | i ∈ S → y ∈ (B i).1}
    have hA (i) : IsClosed (A i) := by
      by_cases hi : i ∈ S
      · simpa [A, hi] using (B i).2
      · simp [A, hi]
    have hcos := ((kernel_compact (N k)).smul x).inter_right H.2
    obtain ⟨y, ⟨hy, hyH⟩, hyS⟩ := hcos.inter_iInter_nonempty A hA fun t ↦ by
      obtain ⟨m, hm⟩ := t.exists_nat_subset_range
      obtain ⟨y, hy, hxy, hyb⟩ := fin m
      exact ⟨y, ⟨mem_smul_set_iff_inv_smul_mem.mpr hxy, hy⟩, mem_iInter₂.mpr fun i hi his ↦
        hyb i his (Finset.mem_range.mp (hm hi))⟩
    exact ⟨y, ⟨hyH, Subgroup.mem_iInf.mpr fun i ↦ Subgroup.mem_iInf.mpr fun hi ↦
      mem_iInter.mp hyS i hi⟩, mem_smul_set_iff_inv_smul_mem.mp hy⟩
  refine ⟨⟨J, hc⟩, ?_, Set.ext fun i ↦ ⟨?_, ?_⟩⟩
  · intro hj
    apply hn
    apply (hj.mul (kernel_compact (N 0))).of_isClosed_subset H.2
    intro x hx
    obtain ⟨y, hy, hv⟩ := meet 0 x hx fun _ _ h ↦ (Nat.not_lt_zero _ h).elim
    exact ⟨y, hy, (x⁻¹ * y)⁻¹, (N 0).val.inv_mem hv, by simp⟩
  · intro hji
    by_contra hi
    obtain ⟨x, hx, hv, hxb⟩ := hmiss i
    obtain ⟨y, hy, hxy⟩ := meet (i + 1) x hx fun j hj hj' ↦
      hle j (ha (show j + 1 ≤ i from lt_of_le_of_ne (Nat.le_of_lt_succ hj')
        (fun heq ↦ hi (heq ▸ hj))) hv)
    have := (B i).1.mul_mem (hji hy) ((B i).1.inv_mem (hle i hxy))
    exact hxb (by simpa using this)
  · intro hi y hy
    exact Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hy.2 i) hi

variable [LocallyCompactSpace G] [SigmaCompactSpace G]

private theorem thicken (H K : Space G) (N : Kernel G) (hlt : K.1 < H.1)
    (hcov : (H.1 : Set G) ⊆ (K.1 : Set G) * (N.val : Set G)) :
    ∃ (M : Kernel G) (B : Space G), M.val ≤ N.val ∧ M.val ≤ B.1 ∧
      (H.1 : Set G) ⊆ ((H.1 ⊓ B.1 : Subgroup G) : Set G) * N.val ∧
      ∃ x ∈ H.1, x ∈ N.val ∧ x ∉ B.1 := by
  obtain ⟨a, ha, haK⟩ := not_subset.mp (show ¬ (H.1 : Set G) ⊆ K.1 from hlt.not_ge)
  obtain ⟨k, hk, x, hx, rfl⟩ := hcov ha
  have hxH : x ∈ H.1 := by simpa using H.1.mul_mem (H.1.inv_mem (hlt.le hk)) ha
  have hxK : x ∉ K.1 := fun h ↦ haK (K.1.mul_mem hk h)
  let W := {v : G | x * v⁻¹ ∉ K.1}
  have hw : W ∈ 𝓝 (1 : G) := by
    have ho : IsOpen W := K.2.isOpen_compl.preimage (by fun_prop)
    exact ho.mem_nhds (by simpa [W] using hxK)
  obtain ⟨V, -, hv, he⟩ := N.property.2
  obtain ⟨M, hm, hs, hV⟩ := exists_normal_subgroup (fun i ↦ V i ∩ W)
    (fun i ↦ inter_mem (hv i).2 hw)
  let L : Kernel G := ⟨M, hm, hV⟩
  have hmn : M ≤ N.val := by
    intro y hy
    change y ∈ (N.val : Set G)
    rw [he]
    exact mem_iInter.mpr fun i ↦ (hs i hy).1
  have hb : (↑(K.1 ⊔ M) : Set G) = (K.1 : Set G) * (M : Set G) :=
    K.1.coe_mul_of_left_le_normalizer_right M (by rw [M.normalizer_eq_top]; exact le_top)
  have hc : IsClosed (↑(K.1 ⊔ M) : Set G) := by
    rw [hb]
    exact K.2.mul_right_of_isCompact (kernel_compact L)
  refine ⟨L, ⟨_, hc⟩, hmn, le_sup_right, ?_, x, hxH, hx, ?_⟩
  · exact hcov.trans (mul_subset_mul (show K.1 ≤ H.1 ⊓ (K.1 ⊔ M) from
      le_inf hlt.le le_sup_left) Subset.rfl)
  · change x ∉ (↑(K.1 ⊔ M) : Set G)
    rw [hb]
    rintro ⟨y, hy, v, hvm, hyx⟩
    exact (hs 0 hvm).2 (by rw [← hyx, mul_inv_cancel_right]; exact hy)

private theorem exists_tests [SigmaCompactSpace (Space G)] (H : Space G)
    (hn : ¬ IsCompact (H.1 : Set G)) :
    ∃ T : Set (Set G), T.Countable ∧ (∀ U ∈ T, IsOpen U) ∧
      ∀ K : Space G, K.1 < H.1 → ∃ U ∈ T, (K.1 : Set G) ⊆ Uᶜ ∧ ¬ (H.1 : Set G) ⊆ Uᶜ := by
  have key : ∃ N : Kernel G, ∀ K : Space G, K.1 < H.1 →
      ¬ (H.1 : Set G) ⊆ (K.1 : Set G) * (N.val : Set G) := by
    by_contra! h
    choose K hlt hcov using h
    obtain ⟨N₀, h₀, -, hv⟩ := exists_normal_subgroup (fun _ ↦ (univ : Set G)) fun _ ↦ univ_mem
    choose f b hf hb hc hx using fun N ↦ thicken H (K N) N (hlt N) (hcov N)
    let N : ℕ → Kernel G := Nat.rec ⟨N₀, h₀, hv⟩ fun _ ↦ f
    let B := fun i ↦ b (N i)
    have ha : Antitone fun i ↦ (N i).val := antitone_nat_of_succ_le fun i ↦ hf (N i)
    have hall : (univ : Set (Set ℕ)).Countable := (countable_profiles B).mono fun S _ ↦
      realize H hn N B ha (fun i ↦ hb (N i)) (fun i ↦ hc (N i)) (fun i ↦ hx (N i)) S
    have : Countable (Set ℕ) := countable_univ_iff.mp hall
    obtain ⟨g, hg⟩ := exists_surjective_nat (Set ℕ)
    exact Function.cantor_surjective g hg
  obtain ⟨N, hN⟩ := key
  obtain ⟨V, ha, hv, he⟩ := N.property.2
  obtain ⟨T, ht, ho, htest⟩ := exists_saturation_tests V ha hv
  refine ⟨T, ht, ho, fun K hlt ↦ ?_⟩
  obtain ⟨x, hx, hnot⟩ := not_subset.mp (hN K hlt)
  rw [he] at hnot
  obtain ⟨U, hu, hk, hxu⟩ := htest _ K.2 x hnot
  exact ⟨U, hu, hk, fun hs ↦ hs hx hxu⟩

end VietorisSubgroups

open VietorisSubgroups

@[expose] public section

namespace MathlibExt.Topology.VietorisSigmaCompactNoncompactSubgroupsKourovka8Problem63Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 8.63 (I. V.
Protasov). UnsolvedMath record UM-00700512 (`KOU-8.63`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

`G` is a Hausdorff locally compact topological group. The `E`-topology on the closed subgroups is
the Vietoris topology, with subbase `{H | H ⊆ U}` and `{H | H ∩ U ≠ ∅}`, `U` open (Protasov writes
`exp X` for the space of closed subsets). Basis: Piskunov's paper works in the Vietoris topology
(zbMATH review, Zbl 0723.22004: Theorem 4, the space of closed subgroups with the Vietoris topology
is σ-compact iff `G` is σ-compact with countably many non-compact closed subgroups), and Protasov's
survey arXiv:1809.00139 defines the Vietoris topology in §2 and lists there both the σ-compact case
(§2.1, ref. [33]) and Theorem 2.3 with the corollary that the space is a k-space for every locally
compact group of countable weight (ref. [35], Protasov 1986, pp. 64-66, the paper the Notebook cites
for 9.46, which it poses for the `E`-topology). The Chabauty reading is excluded: the Chabauty space
of a locally compact group is always compact (survey §1.1), so the hypothesis would always hold and
`ℝ`, with uncountably many closed non-compact subgroups `aℤ`, would refute the statement.
-/

/-- Kourovka 8.63 (I. V. Protasov): if the space of closed subgroups of a locally compact group `G`
is `σ`-compact in the `E`-topology, then `G` has at most countably many closed non-compact
subgroups. -/
def sigmaCompactSubgroupSpaceCountableNoncompact : Prop :=
  ∀ (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G], @SigmaCompactSpace _ (vietorisTopology G) →
    {H : {H : Subgroup G // IsClosed (H : Set G)} | ¬ IsCompact (H.1 : Set G)}.Countable

/--
Resolved true: the Kourovka Archive answers 8.63 "Yes, it is", citing Piskunov, Cardinality of open
σ-compact sets in the space of noncompact subgroups of a topological group (1988), whose Theorem 4
(zbMATH Zbl 0723.22004) states that the space of closed subgroups with the Vietoris topology is
σ-compact exactly when `G` is σ-compact and has countably many non-compact closed subgroups. Source:
E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook,
21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 8.63 (I. V. Protasov);
resolution: A. G. Piskunov, Cardinality of open σ-compact sets in the space of noncompact subgroups
of a topological group, Ukrainian Math. J. 40 (1988), 679-683, Kourovka Archive, Problem 8.63: Yes,
it is (Piskunov); paper, Theorem 4 (zbMATH Zbl 0723.22004), https://doi.org/10.1007/BF01057194.
-/
public theorem sigmaCompactSubgroupSpaceCountableNoncompact_holds :
    sigmaCompactSubgroupSpaceCountableNoncompact := by
  intro G _ _ _ _ _ h
  let : TopologicalSpace (Space G) := vietorisTopology G
  have : SigmaCompactSpace (Space G) := h
  have : SigmaCompactSpace G := VietorisSubgroups.sigmaCompactSpace G
  obtain ⟨E, hc, he⟩ := isSigmaCompact_univ.of_isClosed_subset (isClosed_noncompact G)
    (subset_univ _)
  rw [← he]
  apply countable_iUnion
  intro i
  have hn (H) (hH : H ∈ E i) : ¬ IsCompact (H.1 : Set G) := by
    have : H ∈ ⋃ j, E j := mem_iUnion.mpr ⟨i, hH⟩
    rwa [he] at this
  exact countable_of_tests (hc i) hn fun H hH ↦ exists_tests H (hn H hH)

end MathlibExt.Topology.VietorisSigmaCompactNoncompactSubgroupsKourovka8Problem63Wanted
