/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ReverseMinkowski.Stability
public import MathlibExt.Algebra.Module.ZLattice.SuccessiveMinimaBound
public import MathlibExt.Algebra.Module.ZLattice.LastMinimumProd
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Compactness of the set of stable lattices

This file proves a quantitative form of Mahler's compactness theorem for stable lattices.

* `exists_basis_norm_le_of_linearIndependent`: if a lattice `L` of an `n`-dimensional space
  contains `n` linearly independent vectors of norm at most `R`, then it has a `ℤ`-basis of
  vectors of norm at most `n R`.
* `exists_basis_norm_le_of_isStable`: every full-rank stable lattice of an `n`-dimensional space
  has a `ℤ`-basis of vectors of norm at most `stableBasisBound n = n (√n ^ n + 1)`, since its
  first minimum is at least `1` and its covolume is `1`.
* `isCompact_stableBases`: the set `stableBases E` of linearly independent families
  `B : Fin n → E` of vectors of norm at most `stableBasisBound n` whose `ℤ`-span is stable is
  compact; stability is a closed condition.

## References

* O. Regev, N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics 199(1),
  2024; arXiv:1611.05979v6, Proposition 2.5 (ii), which derives the compactness of the set of
  stable lattices from Mahler's compactness theorem (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.GeometryOfNumbers

set_option autoImplicit false

open Module Real Submodule Filter Topology
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Determinant of a lattice given by generators.** Let $E$ be a finite-dimensional real inner
product space and $v_1, \dots, v_k$ vectors of $E$, linearly independent over $\mathbb{Z}$, such
that the subgroup $\Lambda = \mathbb{Z}v_1 + \dots + \mathbb{Z}v_k$ they generate is discrete. Then
$\det(\Lambda) = \sqrt{\det(\langle v_i, v_j \rangle)_{i,j}}$, the square root of the determinant of
their Gram matrix.

The determinant of a discrete $\mathbb{Z}$-submodule with $\mathbb{Z}$-basis $b_1, \dots, b_k$ is
$\sqrt{\det(\langle b_i, b_j \rangle)_{i,j}}$ (so the zero lattice has determinant $1$), and a
$\mathbb{Z}$-submodule that is not discrete is given determinant $0$. -/
theorem latticeDet_span_of_linearIndependent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ι → E} (hv : LinearIndependent ℤ v) [DiscreteTopology (span ℤ (Set.range v))] :
    latticeDet (span ℤ (Set.range v)) = √(Matrix.gram ℝ v).det := by
  rw [latticeDet_eq_of_basis _ (Basis.span hv)]
  congr 3
  ext i
  simp [Basis.span_apply]

/-- **Independent generators span the space.** Let $E$ be a real inner product space of finite
dimension $n$ and $v_1, \dots, v_n$ vectors of $E$ that are linearly independent over $\mathbb{R}$.
Then the subgroup $\mathbb{Z}v_1 + \dots + \mathbb{Z}v_n$ spans $E$ over $\mathbb{R}$. -/
theorem span_span_of_linearIndependent {B : Fin (finrank ℝ E) → E}
    (hB : LinearIndependent ℝ B) : span ℝ (span ℤ (Set.range B) : Set E) = ⊤ := by
  rw [Submodule.span_span_of_tower]
  exact hB.span_eq_top_of_card_eq_finrank' (by simp)

/-- **Short bases from short independent vectors.** Let $E$ be a real inner product space of finite
dimension $n$ and $L$ a discrete $\mathbb{Z}$-submodule of $E$ that contains $n$ vectors, linearly
independent over $\mathbb{R}$, of norm at most $R$. Then $L$ has a $\mathbb{Z}$-basis
$b_1, \dots, b_n$ with $\|b_i\| \le nR$ for every $i$. -/
theorem exists_basis_norm_le_of_linearIndependent (L : Submodule ℤ E) [DiscreteTopology L]
    (v : Fin (finrank ℝ E) → E) (hv : LinearIndependent ℝ v) (hvL : ∀ i, v i ∈ L) {R : ℝ}
    (hR : ∀ i, ‖v i‖ ≤ R) :
    ∃ b : Basis (Fin (finrank ℝ E)) ℤ L, ∀ i, ‖(b i : E)‖ ≤ finrank ℝ E * R := by
  classical
  obtain ⟨e, he⟩ : ∃ e : Basis (Fin (finrank ℝ E)) ℝ E, ∀ i, e i = v i :=
    ⟨basisOfLinearIndependentOfCardEqFinrank' v hv (by simp), fun i ↦ by simp⟩
  have hvspan : span ℝ (Set.range v) = ⊤ := hv.span_eq_top_of_card_eq_finrank' (by simp)
  have hLspan : span ℝ (L : Set E) = ⊤ := by
    rw [eq_top_iff, ← hvspan]
    exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact hvL i)
  have : IsZLattice ℝ L := ⟨hLspan⟩
  set N := span ℤ (Set.range v) with hN
  have : DiscreteTopology N := discreteTopology_span_of_linearIndependent hv
  have : IsZLattice ℝ N := ⟨span_span_of_linearIndependent hv⟩
  have hNL : N ≤ L := Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hvL i)
  -- the index `D` of `N` in `L`
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have hrel := ZLattice.covolume_div_covolume_eq_relIndex' N L hNL
  obtain ⟨D, hDdef⟩ : ∃ D : ℕ, (N.toAddSubgroup.addSubgroupOf L.toAddSubgroup).index = D :=
    ⟨_, rfl⟩
  have hD0 : D ≠ 0 := by
    intro h0
    rw [AddSubgroup.relIndex, hDdef, h0, Nat.cast_zero] at hrel
    exact (div_pos (ZLattice.covolume_pos N MeasureTheory.volume)
      (ZLattice.covolume_pos L MeasureTheory.volume)).ne' hrel
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.2 (Nat.pos_of_ne_zero hD0)
  have hDmem : ∀ x ∈ L, (D : ℤ) • x ∈ N := by
    intro x hx
    have := AddSubgroup.nsmul_index_mem (N.toAddSubgroup.addSubgroupOf L.toAddSubgroup) ⟨x, hx⟩
    rw [hDdef, AddSubgroup.mem_addSubgroupOf] at this
    rw [natCast_zsmul]
    simpa using this
  -- coordinates in the basis `v`
  have hrepr_sum : ∀ (z : Fin (finrank ℝ E) → ℤ) (j : Fin (finrank ℝ E)),
      e.repr (∑ j', z j' • v j') j = z j := by
    intro z j
    rw [map_sum, Finset.sum_apply']
    simp only [map_zsmul, Finsupp.smul_apply, ← he, Basis.repr_self, Finsupp.single_apply]
    simp
  have hint : ∀ x ∈ L, ∀ j, ∃ m : ℤ, (D : ℝ) * e.repr x j = m := by
    intro x hx j
    obtain ⟨z, hz⟩ := (mem_span_range_iff_exists_fun ℤ).1 (hDmem x hx)
    refine ⟨z j, ?_⟩
    have h1 := hrepr_sum z j
    rw [hz, map_zsmul, Finsupp.smul_apply, zsmul_eq_mul] at h1
    exact_mod_cast h1
  have hrepr_v : ∀ i j, e.repr (v i) j = if i = j then 1 else 0 := by
    intro i j
    rw [← he, Basis.repr_self, Finsupp.single_apply]
  -- the subgroups `H i` of `ℤ`
  let H : Fin (finrank ℝ E) → AddSubgroup ℤ := fun i ↦
    { carrier := {m | ∃ x ∈ L, (∀ j, i < j → e.repr x j = 0) ∧ (D : ℝ) * e.repr x i = m}
      add_mem' := by
        rintro a c ⟨x, hx, hx0, hxa⟩ ⟨y, hy, hy0, hyc⟩
        refine ⟨x + y, L.add_mem hx hy, fun j hj ↦ ?_, ?_⟩
        · rw [map_add, Finsupp.add_apply, hx0 j hj, hy0 j hj, add_zero]
        · rw [map_add, Finsupp.add_apply, mul_add, hxa, hyc]
          push_cast
          ring
      zero_mem' := ⟨0, L.zero_mem, fun j _ ↦ by simp, by simp⟩
      neg_mem' := by
        rintro a ⟨x, hx, hx0, hxa⟩
        refine ⟨-x, L.neg_mem hx, fun j hj ↦ ?_, ?_⟩
        · rw [map_neg, Finsupp.neg_apply, hx0 j hj, neg_zero]
        · rw [map_neg, Finsupp.neg_apply, mul_neg, hxa]
          push_cast
          ring }
  have hmemH : ∀ i (m : ℤ), m ∈ H i ↔
      ∃ x ∈ L, (∀ j, i < j → e.repr x j = 0) ∧ (D : ℝ) * e.repr x i = m := fun _ _ ↦ Iff.rfl
  have hDH : ∀ i, (D : ℤ) ∈ H i := by
    intro i
    rw [hmemH]
    refine ⟨v i, hvL i, fun j hj ↦ ?_, ?_⟩
    · simp [hrepr_v, hj.ne]
    · simp [hrepr_v]
  have hgen : ∀ i, ∃ a : ℤ, 0 < a ∧ a ≤ D ∧ a ∈ H i ∧ ∀ m ∈ H i, a ∣ m := by
    intro i
    have := AddSubgroup.isAddCyclic (H i)
    obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := H i)
    have hdvd : ∀ m ∈ H i, (g : ℤ) ∣ m := by
      intro m hm
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (hg ⟨m, hm⟩)
      refine ⟨k, ?_⟩
      have := congrArg Subtype.val hk
      simp only [AddSubgroup.coe_zsmul, smul_eq_mul] at this
      linarith
    obtain ⟨k, hk⟩ := hdvd _ (hDH i)
    have hg0 : (g : ℤ) ≠ 0 := by
      intro h
      rw [h, zero_mul] at hk
      exact hD0 (by exact_mod_cast hk)
    refine ⟨|(g : ℤ)|, abs_pos.2 hg0, ?_, ?_, fun m hm ↦ (abs_dvd _ _).2 (hdvd m hm)⟩
    · exact Int.le_of_dvd (by exact_mod_cast Nat.pos_of_ne_zero hD0) ((abs_dvd _ _).2 ⟨k, hk⟩)
    · rcases abs_choice (g : ℤ) with h | h
      · rw [h]; exact g.2
      · rw [h]; exact (H i).neg_mem g.2
  choose a ha0 haD haH hadvd using hgen
  have haH' : ∀ i, ∃ x ∈ L, (∀ j, i < j → e.repr x j = 0) ∧ (D : ℝ) * e.repr x i = a i :=
    fun i ↦ (hmemH i (a i)).1 (haH i)
  choose x hxL hx0 hxa using haH'
  -- the reduced vectors
  let fl : Fin (finrank ℝ E) → Fin (finrank ℝ E) → ℤ := fun i j ↦
    if j < i then ⌊e.repr (x i) j⌋ else 0
  let b : Fin (finrank ℝ E) → E := fun i ↦ x i - ∑ j, fl i j • v j
  have hbL : ∀ i, b i ∈ L := fun i ↦
    L.sub_mem (hxL i) (L.sum_mem fun j _ ↦ zsmul_mem (hvL j) _)
  have hbrepr : ∀ i j, e.repr (b i) j = e.repr (x i) j - fl i j := by
    intro i j
    simp only [b, map_sub, Finsupp.sub_apply, hrepr_sum]
  have hbrepr_gt : ∀ i j, i < j → e.repr (b i) j = 0 := by
    intro i j hij
    rw [hbrepr, hx0 i j hij]
    simp [fl, not_lt.2 hij.le]
  have hbrepr_eq : ∀ i, e.repr (b i) i = a i / D := by
    intro i
    rw [hbrepr, eq_div_iff hDpos.ne', ← hxa i]
    simp [fl]
    ring
  have hbrepr_le : ∀ i j, |e.repr (b i) j| ≤ 1 := by
    intro i j
    rcases lt_trichotomy j i with h | h | h
    · rw [hbrepr]
      simp only [fl, h, ite_true]
      rw [← Int.fract, abs_of_nonneg (Int.fract_nonneg _)]
      exact (Int.fract_lt_one _).le
    · rw [h, hbrepr_eq, abs_div, abs_of_pos hDpos, div_le_one hDpos,
        abs_of_pos (by exact_mod_cast ha0 i)]
      exact_mod_cast haD i
    · rw [hbrepr_gt i j h]
      simp
  have hbnorm : ∀ i, ‖b i‖ ≤ finrank ℝ E * R := by
    intro i
    have hsum := e.sum_repr (b i)
    rw [← hsum]
    calc ‖∑ j, e.repr (b i) j • e j‖ ≤ ∑ j, ‖e.repr (b i) j • e j‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin (finrank ℝ E), R := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, he]
          calc |e.repr (b i) j| * ‖v j‖ ≤ 1 * ‖v j‖ :=
                mul_le_mul_of_nonneg_right (hbrepr_le i j) (norm_nonneg _)
            _ ≤ R := by rw [one_mul]; exact hR j
      _ = finrank ℝ E * R := by simp
  -- `b` spans `L`
  have hP : ∀ m : ℕ, ∀ y ∈ L, (∀ j : Fin (finrank ℝ E), m ≤ (j : ℕ) → e.repr y j = 0) →
      y ∈ span ℤ (Set.range b) := by
    intro m
    induction m with
    | zero =>
      intro y _ hy
      have hy0 : y = 0 := by
        apply e.repr.injective
        ext j
        simp [hy j (Nat.zero_le _)]
      rw [hy0]
      exact zero_mem _
    | succ m ihm =>
      intro y hyL hy
      by_cases hm : m < finrank ℝ E
      · set i : Fin (finrank ℝ E) := ⟨m, hm⟩ with hi
        obtain ⟨q, hq⟩ := hint y hyL i
        have hqH : q ∈ H i := by
          rw [hmemH]
          exact ⟨y, hyL, fun j hj ↦ hy j (by rw [Fin.lt_def] at hj; simp only [hi] at hj; omega),
            hq⟩
        obtain ⟨k, hk⟩ := hadvd i q hqH
        have hz : y - k • b i ∈ span ℤ (Set.range b) := by
          refine ihm _ (L.sub_mem hyL (zsmul_mem (hbL i) k)) fun j hj ↦ ?_
          rw [map_sub, map_zsmul, Finsupp.sub_apply, Finsupp.smul_apply, zsmul_eq_mul]
          rcases (show (j : ℕ) = m ∨ m < (j : ℕ) by omega) with h | h
          · have hji : j = i := Fin.ext h
            rw [hji, hbrepr_eq]
            have hq' : (D : ℝ) * e.repr y i = (a i : ℝ) * k := by rw [hq, hk]; push_cast; ring
            field_simp
            linarith
          · have hij : i < j := by rw [Fin.lt_def]; simp only [hi]; omega
            rw [hy j (by omega), hbrepr_gt i j hij]
            simp
        have := add_mem hz (zsmul_mem (subset_span ⟨i, rfl⟩ : b i ∈ span ℤ (Set.range b)) k)
        simpa using this
      · exact ihm y hyL fun j hj ↦ absurd j.2 (by omega)
  have hspan : span ℤ (Set.range b) = L := by
    apply le_antisymm
    · exact Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hbL i)
    · intro y hy
      exact hP (finrank ℝ E) y hy fun j hj ↦ absurd j.2 (by omega)
  have hbR : LinearIndependent ℝ b := by
    refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ (by simp)
    rw [← Submodule.span_span_of_tower ℤ, hspan, hLspan]
  refine ⟨(Basis.span (hbR.restrict_scalars' ℤ)).map (LinearEquiv.ofEq _ _ hspan), fun i ↦ ?_⟩
  simpa [Basis.span_apply] using hbnorm i

/-- **The norm bound for bases of stable lattices.** For a natural number $n$, the bound is
$C_n = n\,(\sqrt{n}^{\,n} + 1)$, that is, $n(n^{n/2} + 1)$.

Source: defined here. -/
noncomputable def stableBasisBound (n : ℕ) : ℝ :=
  n * (√(n : ℝ) ^ n + 1)

/-- **Short bases of stable lattices.** Let $E$ be a real inner product space of finite dimension
$n$ and $L \subseteq E$ a full-rank lattice, that is, a discrete $\mathbb{Z}$-submodule of $E$ whose
real span is $E$, that is stable. Then $L$ has a $\mathbb{Z}$-basis $b_1, \dots, b_n$ with
$\|b_i\| \le C_n = n\,(\sqrt{n}^{\,n} + 1)$ for every $i$.

A $\mathbb{Z}$-submodule $L$ is stable when $\det(L) = 1$ and $\det(L') \ge 1$ for every subgroup
$L' \subseteq L$. The determinant of a discrete $\mathbb{Z}$-submodule with $\mathbb{Z}$-basis
$b_1, \dots, b_k$ is $\sqrt{\det(\langle b_i, b_j \rangle)_{i,j}}$ (so the zero lattice has
determinant $1$), and a $\mathbb{Z}$-submodule that is not discrete is given determinant $0$. -/
theorem exists_basis_norm_le_of_isStable (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (h : IsStable L) :
    ∃ b : Basis (Fin (finrank ℝ E)) ℤ L, ∀ i, ‖(b i : E)‖ ≤ stableBasisBound (finrank ℝ E) := by
  classical
  set n := finrank ℝ E with hn
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · have hrank : finrank ℤ L = n := ZLattice.rank ℝ L
    refine ⟨(finBasis ℤ L).reindex (finCongr hrank), fun i ↦ ?_⟩
    exact absurd i.2 (by omega)
  -- the first minimum is at least `1`
  have hlam : 1 ≤ ZLattice.firstMinimum L := by
    apply le_csInf
    · by_contra hne
      rw [Set.not_nonempty_iff_eq_empty, Set.image_eq_empty] at hne
      have hspan : span ℝ (L : Set E) = ⊥ := by
        rw [Submodule.span_eq_bot]
        intro x hx
        by_contra hx0
        exact (Set.eq_empty_iff_forall_notMem.1 hne) x ⟨hx, hx0⟩
      have htop := IsZLattice.span_top (K := ℝ) (L := L)
      rw [hspan] at htop
      have : finrank ℝ E = 0 := by
        rw [← finrank_top ℝ E, ← htop, finrank_bot]
      omega
    · rintro _ ⟨x, ⟨hx, hx0⟩, rfl⟩
      exact one_le_norm_of_isStable h hx hx0
  have hcov : ZLattice.covolume L = 1 := by rw [← latticeDet_eq_covolume, h.1]
  have hLam : ZLattice.lastMinimum L ≤ √(n : ℝ) ^ n := by
    have h1 := ZLattice.firstMinimum_pow_mul_lastMinimum_le L
    rw [hcov, mul_one] at h1
    have h2 : 1 ≤ ZLattice.firstMinimum L ^ (finrank ℝ E - 1) := one_le_pow₀ hlam
    have h3 : 0 ≤ ZLattice.lastMinimum L := Real.sInf_nonneg fun r hr ↦ hr.1.le
    nlinarith
  -- short linearly independent vectors
  obtain ⟨r, hr0, hrspan⟩ := ZLattice.exists_span_norm_le_eq_top L
  have hne : {r : ℝ | 0 < r ∧ ∃ ω : Fin (finrank ℝ E) → E,
      LinearIndependent ℝ ω ∧ ∀ i, ω i ∈ L ∧ ‖ω i‖ ≤ r}.Nonempty :=
    ⟨r, hr0, (ZLattice.exists_linearIndependent_norm_le_iff_span_eq_top L r).2 hrspan⟩
  have hlt : ZLattice.lastMinimum L < √(n : ℝ) ^ n + 1 := by linarith
  obtain ⟨r', ⟨-, ω, hω, hωL⟩, hr'⟩ := exists_lt_of_csInf_lt hne hlt
  obtain ⟨b, hb⟩ := exists_basis_norm_le_of_linearIndependent L ω hω (fun i ↦ (hωL i).1)
    (R := √(n : ℝ) ^ n + 1) (fun i ↦ (hωL i).2.trans hr'.le)
  exact ⟨b, fun i ↦ (hb i).trans_eq rfl⟩

/-- **Short bases of stable lattices, as a set.** Let $E$ be a real inner product space of finite
dimension $n$. This is the set $\mathcal{B}(E)$ of families $b = (b_1, \dots, b_n) \in E^n$ that are
linearly independent over $\mathbb{R}$, satisfy $\|b_i\| \le C_n$ for every $i$, where
$C_n = n\,(\sqrt{n}^{\,n} + 1)$, and generate a stable subgroup
$\mathbb{Z}b_1 + \dots + \mathbb{Z}b_n$.

A $\mathbb{Z}$-submodule $L$ is stable when $\det(L) = 1$ and $\det(L') \ge 1$ for every subgroup
$L' \subseteq L$. The determinant of a discrete $\mathbb{Z}$-submodule with $\mathbb{Z}$-basis
$b_1, \dots, b_k$ is $\sqrt{\det(\langle b_i, b_j \rangle)_{i,j}}$ (so the zero lattice has
determinant $1$), and a $\mathbb{Z}$-submodule that is not discrete is given determinant $0$.

Source: defined here. -/
def stableBases (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : Set (Fin (finrank ℝ E) → E) :=
  {B | (∀ i, ‖B i‖ ≤ stableBasisBound (finrank ℝ E)) ∧ LinearIndependent ℝ B ∧
    IsStable (span ℤ (Set.range B))}

omit [FiniteDimensional ℝ E] in
/-- **Integer combinations of independent vectors.** Let $E$ be a real inner product space,
$(b_i)_{i \in I}$ a finite family of vectors of $E$ that are linearly independent over $\mathbb{R}$,
and $(z_{li})_{l \in K,\, i \in I}$ an integer matrix with finite index sets whose rows are linearly
independent over $\mathbb{Z}$: the only integer vector $c$ with $\sum_l c_l z_{li} = 0$ for every
$i$ is $c = 0$. Then the vectors $w_l = \sum_i z_{li} b_i$ are linearly independent over
$\mathbb{Z}$. -/
theorem linearIndependent_int_comb {ι κ : Type*} [Fintype ι] [Fintype κ] {B : ι → E}
    (hB : LinearIndependent ℝ B) (Z : κ → ι → ℤ)
    (hZ : ∀ c : κ → ℤ, (∀ i, ∑ l, c l * Z l i = 0) → ∀ l, c l = 0) :
    LinearIndependent ℤ (fun l ↦ ∑ i, Z l i • B i) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  apply hZ c
  have hsum : ∑ i, ((∑ l, c l * Z l i : ℤ) : ℝ) • B i = 0 := by
    rw [← hc]
    simp only [Finset.smul_sum, smul_smul, Int.cast_smul_eq_zsmul, Finset.sum_smul]
    rw [Finset.sum_comm]
  have := Fintype.linearIndependent_iff.1 hB _ hsum
  intro i
  exact_mod_cast this i

omit [FiniteDimensional ℝ E] in
/-- **Gram determinants of integer combinations vary continuously.** Let $E$ be a real inner product
space and $(z_{li})_{l \in K,\, i \in I}$ an integer matrix with finite index sets. The map that
sends a family $(b_i)_{i \in I}$ of vectors of $E$ to the Gram determinant
$\det(\langle w_l, w_{l'} \rangle)_{l,l'}$ of the vectors $w_l = \sum_i z_{li} b_i$ is continuous on
$E^I$. -/
theorem continuous_det_gram_int_comb {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (Z : κ → ι → ℤ) :
    Continuous fun B : ι → E ↦ (Matrix.gram ℝ (fun l ↦ ∑ i, Z l i • B i)).det := by
  refine Continuous.matrix_det ?_
  refine continuous_pi fun l ↦ continuous_pi fun l' ↦ ?_
  simp only [Matrix.gram, Matrix.of_apply]
  exact Continuous.inner (by fun_prop) (by fun_prop)

/-- **Compactness of the short bases of stable lattices.** Let $E$ be a real inner product space of
finite dimension $n$. Then the set $\mathcal{B}(E)$ of families $b = (b_1, \dots, b_n) \in E^n$ that
are linearly independent over $\mathbb{R}$, satisfy $\|b_i\| \le C_n$ for every $i$, where
$C_n = n\,(\sqrt{n}^{\,n} + 1)$, and generate a stable subgroup
$\mathbb{Z}b_1 + \dots + \mathbb{Z}b_n$ is compact in $E^n$.

A $\mathbb{Z}$-submodule $L$ is stable when $\det(L) = 1$ and $\det(L') \ge 1$ for every subgroup
$L' \subseteq L$. The determinant of a discrete $\mathbb{Z}$-submodule with $\mathbb{Z}$-basis
$b_1, \dots, b_k$ is $\sqrt{\det(\langle b_i, b_j \rangle)_{i,j}}$ (so the zero lattice has
determinant $1$), and a $\mathbb{Z}$-submodule that is not discrete is given determinant $0$.

Source: O. Regev and N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics
199 (2024); arXiv:1611.05979v6, Proposition 2.5 (ii), where compactness is stated for the set of
stable lattices rather than for their bases (not read; unverified). -/
theorem isCompact_stableBases : IsCompact (stableBases E) := by
  classical
  set n := finrank ℝ E
  set C := stableBasisBound n
  have hK : IsCompact (Set.univ.pi fun _ : Fin n ↦ Metric.closedBall (0 : E) C) :=
    isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _
  refine hK.of_isClosed_subset ?_ fun B hB ↦ ?_
  swap
  · exact Set.mem_univ_pi.2 fun i ↦ mem_closedBall_zero_iff.2 (hB.1 i)
  refine IsSeqClosed.isClosed fun {Bs} {B} hBs hlim ↦ ?_
  -- the Gram determinant of an integer combination converges
  have hgram : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (Z : κ → Fin n → ℤ),
      Tendsto (fun k ↦ (Matrix.gram ℝ (fun l ↦ ∑ i, Z l i • Bs k i)).det) atTop
        (𝓝 (Matrix.gram ℝ (fun l ↦ ∑ i, Z l i • B i)).det) :=
    fun Z ↦ ((continuous_det_gram_int_comb Z).tendsto B).comp hlim
  have hdetk : ∀ k, (Matrix.gram ℝ (Bs k)).det = 1 := by
    intro k
    have hli := (hBs k).2.1
    have := discreteTopology_span_of_linearIndependent hli
    have h1 := (hBs k).2.2.1
    rw [latticeDet_span_of_linearIndependent (hli.restrict_scalars' ℤ), Real.sqrt_eq_one] at h1
    exact h1
  have hZid : ∀ (B' : Fin n → E), (fun l ↦ ∑ i, (if l = i then (1 : ℤ) else 0) • B' i) = B' := by
    intro B'
    funext l
    simp
  have hdet : (Matrix.gram ℝ B).det = 1 := by
    have := hgram (fun l i ↦ if l = i then (1 : ℤ) else 0)
    simp only [hZid, hdetk] at this
    exact tendsto_nhds_unique tendsto_const_nhds this |>.symm
  have hBli : LinearIndependent ℝ B :=
    Matrix.det_gram_ne_zero_iff_linearIndependent.1 (by rw [hdet]; norm_num)
  refine ⟨fun i ↦ ?_, hBli, ?_⟩
  · have hnorm : Tendsto (fun k ↦ ‖Bs k i‖) atTop (𝓝 ‖B i‖) :=
      ((continuous_apply i).tendsto B |>.comp hlim).norm
    exact le_of_tendsto' hnorm fun k ↦ (hBs k).1 i
  have := discreteTopology_span_of_linearIndependent hBli
  refine ⟨by rw [latticeDet_span_of_linearIndependent (hBli.restrict_scalars' ℤ), hdet,
    Real.sqrt_one], fun M hM ↦ ?_⟩
  have := discreteTopology_of_le hM
  let m := finBasis ℤ M
  have hmem : ∀ l, ∃ z : Fin n → ℤ, ∑ i, z i • B i = (m l : E) :=
    fun l ↦ (mem_span_range_iff_exists_fun ℤ).1 (hM (m l).2)
  choose Z hZ using hmem
  have hm : (fun l ↦ ∑ i, Z l i • B i) = fun l ↦ (m l : E) := funext hZ
  have hZinj : ∀ c : Fin (finrank ℤ M) → ℤ, (∀ i, ∑ l, c l * Z l i = 0) → ∀ l, c l = 0 := by
    intro c hc
    have hmli : LinearIndependent ℤ (fun l ↦ (m l : E)) :=
      m.linearIndependent.map' M.subtype M.ker_subtype
    apply Fintype.linearIndependent_iff.1 hmli
    simp only [← hZ, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, hc, zero_smul, Finset.sum_const_zero]
  rw [latticeDet_eq_of_basis M m, ← hm]
  have hk : ∀ k, 1 ≤ (Matrix.gram ℝ (fun l ↦ ∑ i, Z l i • Bs k i)).det := by
    intro k
    have hli := (hBs k).2.1
    have := discreteTopology_span_of_linearIndependent hli
    have hle : span ℤ (Set.range fun l ↦ ∑ i, Z l i • Bs k i) ≤ span ℤ (Set.range (Bs k)) :=
      Submodule.span_le.2 (by
        rintro _ ⟨l, rfl⟩
        exact Submodule.sum_mem _ fun i _ ↦
          zsmul_mem (Submodule.subset_span (Set.mem_range_self i)) _)
    have := discreteTopology_of_le hle
    have h1 := (hBs k).2.2.2 _ hle
    rw [latticeDet_span_of_linearIndependent (linearIndependent_int_comb hli Z hZinj)] at h1
    by_contra hlt
    push Not at hlt
    have h0 : 0 ≤ (Matrix.gram ℝ (fun l ↦ ∑ i, Z l i • Bs k i)).det :=
      Matrix.PosSemidef.det_nonneg (Matrix.posSemidef_gram ℝ _)
    have : √(Matrix.gram ℝ (fun l ↦ ∑ i, Z l i • Bs k i)).det < 1 := by
      rw [Real.sqrt_lt' one_pos, one_pow]
      exact hlt
    linarith
  have hlim' := ge_of_tendsto' (hgram Z) hk
  rw [Real.one_le_sqrt]
  exact hlim'

end MathlibExt.GeometryOfNumbers
