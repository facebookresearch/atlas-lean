/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MeromorphicCoefficientCompletion
import MathlibExt.AlgebraicGeometry.MeromorphicGroupFactorizationPuncturedParameterUnit
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Sheaves.CommRingCat

/-!
# Restriction of finite-pole coefficients to a punctured chart

On a pole chart of a divisor with a Cartier atlas, restriction embeds the localization of the
chart ring at its parameter into the punctured sections when the parameter restricts to a unit.

## References

* [L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*
  (§§III.3 and VI.1)][farguesScholzeGeometrizationV4] (not read; unverified).
* [A. Beauville and Y. Laszlo, *Un lemme de descente*
  (pp. 335–340)][beauvilleLaszlo1995Descente] (not read; unverified).
-/

open CategoryTheory Opposite Topology TopologicalSpace Filter Set Function
open scoped Pointwise Uniformity
open AlgebraicGeometry MathlibExt.AlgebraicGeometry
open AnalyticGroupTorsorSites AnalyticTateAdicModels AffineAdicSpectra
open AnalyticBundleModifications AnalyticMeromorphicCoordinates MeromorphicCoefficientCompletion
open MathlibExt.RingTheory.CompleteHuberPairModels

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace WantedExt.AlgebraicGeometry.MeromorphicGroupFactorization

section

variable {p : ℕ} (P : TatePair p)

-- Powers of a topologically nilpotent unit scale the ring of definition through a basis at zero.
private theorem lattice_basis (v : P.ringˣ) (hn : IsTopologicallyNilpotent (v : P.ring)) :
    (𝓝 (0 : P.ring)).HasBasis (fun _ : ℕ ↦ True)
      (fun n ↦ (v ^ n) • (P.definition.ring : Set P.ring)) := by
  let L := P.definition.ring
  have hL : (L : Set P.ring) ∈ 𝓝 0 := P.definition.open_ring.mem_nhds L.zero_mem
  constructor
  intro S
  constructor
  · intro hS
    have hsub : ((↑) : L → P.ring) ⁻¹' S ∈ 𝓝 (0 : L) := continuous_subtype_val.continuousAt hS
    obtain ⟨m, _, hm⟩ := P.definition.adic.hasBasis_nhds_zero.mem_iff.mp hsub
    let J := P.definition.ideal ^ m
    have hJ : ((↑) : L → P.ring) '' (J : Set L) ∈ 𝓝 0 := by
      have ho := P.definition.open_ring.isOpenEmbedding_subtypeVal
      exact ho.isOpenMap.image_mem_nhds
        (P.definition.adic.hasBasis_nhds_zero.mem_of_mem (i := m) trivial)
    obtain ⟨n, z, hz, he⟩ := hn.exists_pow_mem_of_mem_nhds hJ
    refine ⟨n, trivial, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    change (v : P.ring) ^ n * a ∈ S
    rw [← he]
    exact hm (J.mul_mem_right (⟨a, ha⟩ : L) hz)
  · rintro ⟨n, _, hnS⟩
    apply mem_of_superset _ hnS
    simpa using (Homeomorph.smul (v ^ n)).isOpenMap.image_mem_nhds (x := (0 : P.ring)) hL

private theorem tendsto_pow_smul {v : P.ringˣ} (hv : (v : P.ring) ∈ P.definition.ring)
    (hn : IsTopologicallyNilpotent (v : P.ring)) (b : ℕ → P.ring)
    (hb : ∀ n, b n ∈ P.definition.ring) : Tendsto (fun n ↦ v ^ n • b n) atTop (𝓝 0) := by
  apply (lattice_basis P v hn).tendsto_right_iff.mpr
  intro m _
  filter_upwards [eventually_ge_atTop m] with n hn'
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn'
  refine ⟨(v : P.ring) ^ k * b (m + k),
    P.definition.ring.mul_mem (P.definition.ring.pow_mem hv k) (hb _), ?_⟩
  simp [Units.smul_def, pow_add, mul_assoc]

private theorem exists_pow_smul_mem {v : P.ringˣ}
    (hn : IsTopologicallyNilpotent (v : P.ring)) (x : P.ring) :
    ∃ n : ℕ, v ^ n • x ∈ P.definition.ring := by
  have ht : Tendsto (fun n : ℕ ↦ (v : P.ring) ^ n * x) atTop (𝓝 0) := by
    simpa using hn.mul_const x
  exact (ht.eventually_mem (P.definition.open_ring.mem_nhds P.definition.ring.zero_mem)).exists

-- In the closed ideal tR, Baire gives a neighborhood of zero in the closure of tL, where L is
-- the ring of definition.
private theorem closure_mul_lattice_mem_nhds {v : P.ringˣ}
    (hn : IsTopologicallyNilpotent (v : P.ring)) (t : P.ring)
    (hclosed : IsClosed (Set.range (t * ·))) :
    ∃ m : ℕ, ∀ x : P.ring, t * x ∈ v ^ m • (P.definition.ring : Set P.ring) →
      t * x ∈ closure ((t * ·) '' (P.definition.ring : Set P.ring)) := by
  let L := P.definition.ring
  let B := Ideal.span {t}
  have memB (x : P.ring) : x ∈ B ↔ ∃ y, t * y = x := by
    simp [B, Ideal.mem_span_singleton, dvd_def, eq_comm]
  have Bclosed : IsClosed (B : Set P.ring) := by
    rwa [show (B : Set P.ring) = range (t * ·) from Set.ext memB]
  have : (𝓝 (0 : P.ring)).IsCountablyGenerated := (lattice_basis P v hn).isCountablyGenerated
  have : (𝓤 P.ring).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  have : (𝓤 B).IsCountablyGenerated := by
    rw [uniformity_subtype]
    infer_instance
  have : CompleteSpace B := Bclosed.completeSpace_coe
  let f : P.ring →+ B := (AddMonoidHom.mulLeft t).codRestrict B.toAddSubgroup
    (fun x ↦ (memB _).mpr ⟨x, rfl⟩)
  let H := L.toAddSubgroup.map f
  let K := H.topologicalClosure
  let C (n : ℕ) : Set B := (fun x : B ↦ (v ^ n : P.ringˣ) • x) ⁻¹' (K : Set B)
  have hC (n : ℕ) : IsClosed (C n) := H.isClosed_topologicalClosure.preimage (by fun_prop)
  have hcov : ⋃ n, C n = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨a, ha⟩ := (memB _).mp x.property
    obtain ⟨n, hn⟩ := exists_pow_smul_mem P hn a
    apply mem_iUnion.mpr
    refine ⟨n, H.le_topologicalClosure ⟨v ^ n • a, hn, ?_⟩⟩
    apply Subtype.ext
    change t * ((v : P.ring) ^ n * a) = (v : P.ring) ^ n * x.val
    rw [← ha, mul_left_comm]
  obtain ⟨n, y, hy⟩ := nonempty_interior_of_iUnion_of_closed hC hcov
  have h0 : (K : Set B) ∈ 𝓝 0 := by
    have hu : (C n) ∈ 𝓝 y := mem_interior_iff_mem_nhds.mp hy
    have himg := (Homeomorph.smul (v ^ n) (α := B)).isOpenMap.image_mem_nhds hu
    have hKy : (K : Set B) ∈ 𝓝 (v ^ n • y) := mem_of_superset himg (image_preimage_subset ..)
    exact (K.isOpen_of_mem_nhds hKy).mem_nhds K.zero_mem
  obtain ⟨m, _, hm⟩ := ((lattice_basis P v hn).comap ((↑) : B → P.ring)).mem_iff.mp
    (show (K : Set B) ∈ comap ((↑) : B → P.ring) (𝓝 0) from
      (nhds_subtype (B : Set P.ring) (0 : B)) ▸ h0)
  refine ⟨m, fun x hx ↦ ?_⟩
  have hx' : f x ∈ K := hm (a := f x) hx
  apply map_mem_closure (f := ((↑) : B → P.ring)) continuous_subtype_val (s := (H : Set B)) hx'
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨a, ha, rfl⟩

-- Turn the preceding approximate bound into an exact division bound by summing the successive
-- approximations in the complete ring. Regularity lets us cancel t at the end.
private theorem bounded_division {v : P.ringˣ} (hv : (v : P.ring) ∈ P.definition.ring)
    (hn : IsTopologicallyNilpotent (v : P.ring)) (t : P.ring) (ht : IsRegular t)
    (hclosed : IsClosed (Set.range (t * ·))) :
    ∃ m : ℕ, ∀ x : P.ring, t * x ∈ v ^ m • (P.definition.ring : Set P.ring) →
      x ∈ P.definition.ring := by
  classical
  let L := P.definition.ring
  have hnon : NonarchimedeanAddGroup P.ring := by
    constructor
    intro U hU
    obtain ⟨n, _, h⟩ := (lattice_basis P v hn).mem_iff.mp hU
    exact ⟨⟨(v ^ n) • L.toAddSubgroup, P.definition.open_ring.smul (v ^ n)⟩, h⟩
  obtain ⟨m, hm⟩ := closure_mul_lattice_mem_nhds P hn t hclosed
  refine ⟨m, ?_⟩
  intro x hx
  let S := {z : P.ring | t * z ∈ v ^ m • (L : Set P.ring)}
  have hstep (z : S) : ∃ a : L, ∃ z' : S, z.val = a.val + v • z'.val := by
    have hsmall := (lattice_basis P v hn).mem_of_mem (i := m + 1) trivial
    have hz : Tendsto (fun w : P.ring ↦ t * z.val - w) (𝓝 (t * z.val)) (𝓝 0) := by
      rw [← sub_self (t * z.val)]
      exact ((continuous_const (y := t * z.val)).sub continuous_id).tendsto (t * z.val)
    obtain ⟨_, hdiff, a, ha, rfl⟩ := mem_closure_iff_nhds.mp (hm z.val z.property) _ (hz hsmall)
    obtain ⟨b, hb, he⟩ := hdiff
    let z' := v⁻¹ • (z.val - a)
    have htz : t * (v • z') = v ^ (m + 1) • b := by
      simp only [z', smul_inv_smul, mul_sub]
      exact he.symm
    have htz' : t * z' = v ^ m • b := by
      apply (MulAction.injective v)
      simpa [Units.smul_def, pow_succ, mul_assoc, mul_comm, mul_left_comm] using htz
    exact ⟨⟨a, ha⟩, ⟨z', b, hb, htz'.symm⟩, by simp [z']⟩
  choose a next hnxt using hstep
  let z (n : ℕ) : S := next^[n] ⟨x, hx⟩
  let s (n : ℕ) : P.ring := v ^ n • (a (z n)).val
  have hsum (n : ℕ) : (∑ i ∈ Finset.range n, s i) + v ^ n • (z n).val = x := by
    induction n with
    | zero => simp [z]
    | succ n ih =>
      rw [Finset.sum_range_succ, add_assoc, pow_succ, mul_smul]
      change _ + (v ^ n • (a (z n)).val + v ^ n • v • (z (n + 1)).val) = x
      rw [← smul_add]
      simpa only [z, Function.iterate_succ_apply', ← hnxt] using ih
  have hs : Summable s := (NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero _).2 (by
    rw [Nat.cofinite_eq_atTop]
    exact tendsto_pow_smul P hv hn _ fun n ↦ (a (z n)).property)
  have htz (n : ℕ) : t * (z n).val ∈ L := by
    obtain ⟨b, hb, he⟩ := (z n).property
    rw [← he]
    exact L.mul_mem (L.pow_mem hv m) hb
  have he : t * (∑' n, s n) = t * x := by
    have hlim := (hs.hasSum.tendsto_sum_nat.const_mul t).add (tendsto_pow_smul P hv hn _ htz)
    simp only [add_zero] at hlim
    refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr (fun n ↦ ?_))
    rw [← hsum n, mul_add]
    simp [Units.smul_def, mul_left_comm]
  rw [← ht.left he]
  apply (L.toAddSubgroup.isClosed_of_isOpen P.definition.open_ring).mem_of_tendsto
    hs.hasSum.tendsto_sum_nat
  exact Eventually.of_forall fun n ↦
    L.sum_mem (fun i _ ↦ L.mul_mem (L.pow_mem hv i) (a (z i)).property)

-- With w = 1 + t/v^(m+1), division by w improves the lattice bound by one power of v.
private theorem divisor_shift_bound {v : P.ringˣ} (hv : (v : P.ring) ∈ P.definition.ring)
    (hn : IsTopologicallyNilpotent (v : P.ring)) (t : P.ring) (m : ℕ)
    (hm : ∀ x : P.ring, t * x ∈ v ^ m • (P.definition.ring : Set P.ring) → x ∈ P.definition.ring)
    (w : P.ring) (hw : (v : P.ring) ^ (m + 1) * (w - 1) = t) (x : P.ring)
    (hx : w * x ∈ P.definition.ring) : v⁻¹ • x ∈ P.definition.ring := by
  let L := P.definition.ring
  have step {a : P.ring} (ha : a ∈ L) (hwa : w * a ∈ L) : v⁻¹ • a ∈ L := by
    apply hm
    exact ⟨w * a - a, L.sub_mem hwa ha, by
      change (v : P.ring) ^ m * (w * a - a) = t * ((↑v⁻¹ : P.ring) * a)
      rw [← hw, pow_succ]
      linear_combination - ((v : P.ring) ^ m * (w - 1) * a) * v.mul_inv⟩
  obtain ⟨k, hk⟩ := exists_pow_smul_mem P hn x
  suffices ∀ (k : ℕ) (a : P.ring), w * a ∈ L → v ^ k • a ∈ L → v⁻¹ • a ∈ L from this k x hx hk
  intro k
  induction k with
  | zero =>
    intro a hw ha
    exact step (by simpa using ha) hw
  | succ k ih =>
    intro a hwa ha
    apply step _ hwa
    have hwva : w * (v • a) ∈ L := by
      change w * ((v : P.ring) * a) ∈ L
      rw [mul_left_comm]
      exact L.mul_mem hv hwa
    simpa using ih (v • a) hwva (by simpa [pow_succ, mul_smul] using ha)

private theorem quotients_tendsto_zero {v : P.ringˣ} (hv : (v : P.ring) ∈ P.definition.ring)
    (hn : IsTopologicallyNilpotent (v : P.ring)) {w a : P.ring} (b : ℕ → P.ring)
    (h₀ : b 0 = a) (hb : ∀ n, w * b (n + 1) = b n)
    (hs : ∀ x, w * x ∈ P.definition.ring → v⁻¹ • x ∈ P.definition.ring) :
    Tendsto b atTop (𝓝 0) ∧ ∀ n, w ^ n * b n = a := by
  obtain ⟨k, hk⟩ := exists_pow_smul_mem P hn a
  let c (n : ℕ) := (v⁻¹ ^ n * v ^ k) • b n
  have hc (n : ℕ) : c n ∈ P.definition.ring := by
    induction n with
    | zero => simpa [c, h₀] using hk
    | succ n ih =>
      have hw : w * ((v⁻¹ ^ n * v ^ k) • b (n + 1)) = c n := by
        change w * (_ * b (n + 1)) = _ * b n
        rw [mul_left_comm, hb]
      change (v⁻¹ ^ (n + 1) * v ^ k) • b (n + 1) ∈ _
      rw [pow_succ', mul_assoc, mul_smul]
      exact hs _ (hw ▸ ih)
  constructor
  · have ht := (tendsto_pow_smul P hv hn c hc).const_smul ((v ^ k)⁻¹)
    simpa [c, smul_smul, ← mul_assoc] using ht
  · intro n
    induction n with
    | zero => simpa using h₀
    | succ n ih => rw [pow_succ, mul_assoc, hb, ih]

end

private abbrev res (S : LocallyRingedSpace) {V W : Opens S} (h : W ≤ V) :=
  (S.presheaf.map (homOfLE h).op).hom

-- Divide by u on its unit locus and glue to zero on V. The quotient is still supported off V.
private theorem divide_supported (S : LocallyRingedSpace) (V : Opens S)
    (u a : S.presheaf.obj (op ⊤)) (ha : res S (le_top (a := V)) a = 0)
    (hcover : V ⊔ S.toRingedSpace.basicOpen u = ⊤) :
    ∃ b : S.presheaf.obj (op ⊤), u * b = a ∧ res S (le_top (a := V)) b = 0 := by
  classical
  let W := S.toRingedSpace.basicOpen u
  let e := S.sheaf.objSupIsoProdEqLocus V W
  let v : (S.presheaf.obj (op W))ˣ := (S.toRingedSpace.isUnit_res_basicOpen u).unit
  have hv : (v : S.presheaf.obj (op W)) = res S (le_top (a := W)) u := rfl
  let c := (↑v⁻¹ : S.presheaf.obj (op W)) * res S (le_top (a := W)) a
  have hc : res S (inf_le_right (a := V) (b := W)) c = 0 := by
    dsimp only [c]
    have hVW : res S (inf_le_right (a := V) (b := W)) (res S le_top a) =
        res S inf_le_left (res S (le_top (a := V)) a) :=
      (TopCat.Presheaf.restrict_restrict (F := S.presheaf) inf_le_right le_top a).trans
        (TopCat.Presheaf.restrict_restrict (F := S.presheaf) inf_le_left le_top a).symm
    rw [map_mul, hVW, ha, map_zero, mul_zero]
  let z := e.inv ⟨(0, c), by
    change res S inf_le_left 0 = res S inf_le_right c
    rw [map_zero, hc]⟩
  let b := res S hcover.ge z
  have hV : res S (le_top (a := V)) b = 0 := by
    rw [show res S (le_top (a := V)) b = res S le_sup_left z from
      TopCat.Presheaf.restrict_restrict (F := S.presheaf) le_top hcover.ge z]
    exact S.sheaf.objSupIsoProdEqLocus_inv_fst V W _
  have hW : res S (le_top (a := W)) b = c := by
    rw [show res S (le_top (a := W)) b = res S le_sup_right z from
      TopCat.Presheaf.restrict_restrict (F := S.presheaf) le_top hcover.ge z]
    exact S.sheaf.objSupIsoProdEqLocus_inv_snd V W _
  refine ⟨b, ?_, hV⟩
  apply S.sheaf.eq_of_locally_eq₂ (homOfLE (le_top (a := V))) (homOfLE (le_top (a := W))) hcover.ge
  · change res S _ (u * b) = res S _ a
    rw [map_mul, hV, ha, mul_zero]
  · change res S _ (u * b) = res S _ a
    rw [map_mul, hW, ← hv, show c = _ from rfl, ← mul_assoc, v.mul_inv, one_mul]

-- On a rational neighborhood inside |w| ≤ 1 its powers are bounded. Thus the same coefficient
-- a = w^n bₙ restricts to zero if bₙ tends to zero.
private theorem germ_eq_zero_of_bounded_powers {p : ℕ} {P : TatePair p} (M : AffinoidModel p P)
    (w a : P.ring) (b : ℕ → P.ring) (hb : Tendsto b atTop (𝓝 0))
    (ha : ∀ n, w ^ n * b n = a) (x : M.valued.space)
    (hx : (M.point x).val.relation.vle w 1) :
    M.valued.space.presheaf.Γgerm x (M.globalRing a) = 0 := by
  have hop : IsOpen (basicOpen w (1 : P.ring)) := isOpen_generateFrom_of_mem
    (show basicOpen w 1 ∈ {U | ∃ a b : P.ring, U = basicOpen a b} from ⟨w, 1, rfl⟩)
  let O : Opens M.valued.space := ⟨(fun y ↦ (M.point y).val) ⁻¹' basicOpen w 1,
    hop.preimage (continuous_subtype_val.comp M.point.continuous)⟩
  have hxO : x ∈ O := ⟨hx, (M.point x).val.relation.not_vle_one_zero⟩
  obtain ⟨R, hxR, hRO⟩ := M.rational_basis O x hxO
  let V : Opens M.valued.space :=
    ⟨M.point ⁻¹' (R.domain : Set P.Space), R.domain.isOpen.preimage M.point.continuous⟩
  let g := R.map.hom
  have hplus : g w ∈ R.pair.plus := by
    apply (M.rational_integral R V rfl (g w)).mpr
    intro y hy
    have hwy : (M.point y).val.relation.vle w 1 := (hRO hy).1
    have hval := (M.valuation_normalized y w 1).mpr hwy
    rw [M.rational_constants, M.valued.space.presheaf.germ_res_apply]
    simpa using hval
  have hbound := (R.pair.powerbounded_mem _).mp (R.pair.plus_bound hplus)
  have hg : Tendsto (fun n ↦ g (b n)) atTop (𝓝 0) := by
    rw [← g.map_zero]
    exact (R.map.continuous.tendsto 0).comp hb
  have hlim : Tendsto (fun n : ℕ ↦ g (b n) * g w ^ n) atTop (𝓝 0) := by
    intro U hU
    obtain ⟨T, hT, hTU⟩ := hbound U hU
    exact (hg.eventually_mem hT).mono fun n hn ↦ hTU _ hn _ ⟨n, rfl⟩
  have hga : g a = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ by
    rw [← ha n, map_mul, map_pow, mul_comm]) hlim
  have hr := M.rational_constants R V rfl a
  rw [show R.map.hom a = 0 from hga, map_zero] at hr
  change M.valued.space.presheaf.germ ⊤ x (by trivial) (M.globalRing a) = 0
  rw [← M.valued.space.presheaf.germ_res_apply (homOfLE (le_top (a := V))) x hxR (M.globalRing a),
    ← hr, map_zero]

-- The affinoid charts detect sections and have Hausdorff rings of global sections.
private theorem isClosed_zero_sections (p : ℕ) (X : AnalyticAdicSpace p) :
    @IsClosed _ (X.obj.sectionTopology ⊤) ({0} : Set (X.obj.space.presheaf.obj (op ⊤))) := by
  let _ : TopologicalSpace (X.obj.space.presheaf.obj (op ⊤)) := X.obj.sectionTopology ⊤
  obtain ⟨I, P, M, f, _, hi, _, _, hc⟩ := X.property
  let ringMap (i : I) := ((f i).val.c.app (op ⊤)).hom
  have hzero (i : I) : @IsClosed _ (X.obj.sectionTopology ⊤) (ringMap i ⁻¹' {0}) := by
    let _ : TopologicalSpace ((M i).valued.space.presheaf.obj (op ⊤)) :=
      (M i).valued.sectionTopology ⊤
    have hcont := (f i).property.2 ⊤
    have hiso := (M i).globalRing_symm_continuous
    have he : ringMap i ⁻¹' ({0} : Set _) =
        (fun a ↦ (M i).globalRing.symm (ringMap i a)) ⁻¹' {0} := by
      ext a
      change (ringMap i a = 0) ↔ (M i).globalRing.symm (ringMap i a) = 0
      simp
    rw [he]
    exact (isClosed_singleton (X := (P i).ring)).preimage (hiso.comp hcont)
  have he : ({0} : Set (X.obj.space.presheaf.obj (op ⊤))) = ⋂ i, ringMap i ⁻¹' {0} := by
    ext a
    simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_preimage]
    refine ⟨fun h i ↦ h ▸ map_zero _, fun ha ↦ ?_⟩
    apply TopCat.Presheaf.section_ext X.obj.space.toSheafedSpace.sheaf ⊤
    intro x hx
    obtain ⟨i, y, rfl⟩ := hc x
    have := hi i y
    apply (ConcreteCategory.bijective_of_isIso ((f i).val.stalkMap y)).1
    exact (LocallyRingedSpace.stalkMap_germ_apply (f i).val ⊤ y (by trivial) a).trans
      ((congrArg ((M i).valued.space.presheaf.germ ⊤ y (by trivial))
        ((ha i).trans (map_zero (ringMap i)).symm)).trans
        (LocallyRingedSpace.stalkMap_germ_apply (f i).val ⊤ y (by trivial) 0).symm)
  rw [he]
  exact isClosed_iInter hzero

section

variable (p : ℕ) (E : Type) [Field E]
  {X D : ESpace p E} (d : D ⟶ X) (U : Puncture p E d)
  (Q : PoleChart p E d U)

private theorem divisorKernel_top :
    divisorKernel p E Q.divisorMap ⊤ = Ideal.span {Q.parameter} := by
  have h := Q.ideal ⊤
  simp only [homOfLE_refl, op_id] at h
  rw [Q.space.left.obj.space.presheaf.map_id (op ⊤)] at h
  exact h

private theorem isClosed_parameter_ideal : @IsClosed _ (Q.space.left.obj.sectionTopology ⊤)
    (Ideal.span {Q.parameter} : Ideal (SectionRing p E Q.space)) := by
  rw [← divisorKernel_top p E d U Q]
  let _ : TopologicalSpace (SectionRing p E Q.space) := Q.space.left.obj.sectionTopology ⊤
  let _ : TopologicalSpace (SectionRing p E Q.divisor) := Q.divisor.left.obj.sectionTopology ⊤
  have hc : Continuous (sectionMap p E Q.divisorMap) := Q.divisorMap.left.hom.property.2 ⊤
  exact (isClosed_zero_sections p Q.divisor.left).preimage hc

private theorem parameter_isRegular : IsRegular Q.parameter := by
  apply (Commute.isRegular_iff (Commute.all _)).2
  intro a b hab
  apply TopCat.Presheaf.section_ext Q.space.left.obj.space.toSheafedSpace.sheaf ⊤
  intro x hx
  apply (Q.regular x).left
  let g := (Q.space.left.obj.space.presheaf.germ ⊤ x hx).hom
  exact (map_mul g _ _).symm.trans ((congrArg g hab).trans (map_mul g _ _))

end

private theorem section_eq_zero_of_supported {p : ℕ} {P : TatePair p} (M : AffinoidModel p P)
    (Y : ValuedSpace) (hY : Y = M.valued) (V : Opens Y.space)
    (t s : Y.space.presheaf.obj (op ⊤)) (ht : IsRegular t)
    (hclosed : @IsClosed _ (Y.sectionTopology ⊤) (Ideal.span {t} : Ideal _))
    (hs : res Y.space (le_top (a := V)) s = 0)
    (hdiv : ∀ (c : Y.space.presheaf.obj (op ⊤)) (x : Y.space), x ∉ V →
      let g := Y.space.presheaf.Γgerm x
      IsUnit (g (c * t + 1)) ∧ (Y.valuation x).vle (g (c * t + 1)) 1) : s = 0 := by
  classical
  subst Y
  let e := M.globalRing
  let T := e.symm t
  have hT : IsRegular T := by
    apply (Commute.isRegular_iff (Commute.all _)).2
    intro a b hab
    apply e.injective
    apply ht.left
    simpa [T, e] using congrArg e hab
  have hcl : IsClosed (Set.range (T * ·)) := by
    have heq : Set.range (T * ·) = e ⁻¹' (Ideal.span {t} : Ideal _) := by
      ext y
      change (∃ x, T * x = y) ↔ e y ∈ Ideal.span {t}
      rw [Ideal.mem_span_singleton]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨e x, by simp [T]⟩
      · rintro ⟨z, hz⟩
        exact ⟨e.symm z, e.injective (by simp [T, hz])⟩
    rw [heq]
    let _ := M.valued.sectionTopology ⊤
    exact hclosed.preimage M.globalRing_continuous
  have hL := P.parameter_nilpotent.eventually_mem
    (P.definition.open_ring.mem_nhds P.definition.ring.zero_mem)
  obtain ⟨k, hkL, hk⟩ := (hL.and (eventually_gt_atTop 0)).exists
  let v := P.parameter ^ k
  have hv : (v : P.ring) ∈ P.definition.ring := hkL
  have hn : IsTopologicallyNilpotent (v : P.ring) := by
    have hkn : Tendsto (fun n : ℕ ↦ k * n) atTop atTop := tendsto_atTop_mono
      (fun n ↦ Nat.le_mul_of_pos_left n hk) tendsto_id
    exact (show Tendsto (fun n : ℕ ↦ ((P.parameter : P.ring) ^ k) ^ n) atTop (𝓝 0) by
      simp only [← pow_mul]
      exact P.parameter_nilpotent.comp hkn)
  obtain ⟨m, hm⟩ := bounded_division P hv hn T hT hcl
  -- This w is a unit along the divisor and divides every section supported there.
  let c : P.ring := ↑((v ^ (m + 1))⁻¹)
  let w := c * T + 1
  have hw : (v : P.ring) ^ (m + 1) * (w - 1) = T := by
    change ↑(v ^ (m + 1)) * ((c * T + 1) - 1) = T
    rw [add_sub_cancel_right, ← mul_assoc, (v ^ (m + 1)).mul_inv, one_mul]
  have hew : e w = e c * t + 1 := by simp [w, T]
  let S := M.valued.space
  let K := RingHom.ker ((res S (le_top (a := V))).comp e.toRingHom)
  have hcover : V ⊔ S.toRingedSpace.basicOpen (e w) = ⊤ := by
    apply top_unique
    intro x _
    by_cases hx : x ∈ V
    · exact Or.inl hx
    · exact Or.inr ((S.toRingedSpace.mem_top_basicOpen _ _).mpr (hew ▸ (hdiv (e c) x hx).1))
  have hstep (a : K) : ∃ b : K, w * b.val = a.val := by
    obtain ⟨b, hb, hbV⟩ := divide_supported S V (e w) (e a.val) a.property hcover
    refine ⟨⟨e.symm b, ?_⟩, ?_⟩
    · change res S _ (e (e.symm b)) = 0
      simpa using hbV
    · apply e.injective
      simpa using hb
  -- Repeated division gives small quotients globally; the bounded rational neighborhoods
  -- detect the original section at the points outside V.
  choose next hnext using hstep
  have hsK : e.symm s ∈ K := by
    change res S _ (e (e.symm s)) = 0
    simpa using hs
  let b (n : ℕ) := (next^[n] ⟨e.symm s, hsK⟩).val
  obtain ⟨hlim, hpow⟩ := quotients_tendsto_zero P hv hn b (show b 0 = e.symm s from rfl)
    (fun n ↦ by
      simpa only [b, Function.iterate_succ_apply'] using hnext (next^[n] ⟨e.symm s, hsK⟩))
    (divisor_shift_bound P hv hn T m hm w hw)
  apply TopCat.Presheaf.section_ext S.sheaf ⊤
  intro x hx
  by_cases hxV : x ∈ V
  · exact (S.presheaf.germ_res_apply (homOfLE (le_top (a := V))) x hxV s).symm.trans
      ((congrArg (S.presheaf.germ V x hxV) hs).trans (by simp))
  · have hxw : (M.point x).val.relation.vle w 1 := (M.valuation_normalized x w 1).mp (by
      rw [M.globalRing.map_one, map_one]
      change (M.valued.valuation x).vle (S.presheaf.Γgerm x (e w)) 1
      rw [hew]
      exact (hdiv (e c) x hxV).2)
    have hzero := germ_eq_zero_of_bounded_powers M w (e.symm s) b hlim hpow x hxw
    change S.presheaf.Γgerm x s = S.presheaf.Γgerm x 0
    rw [map_zero]
    change S.presheaf.Γgerm x (e (e.symm s)) = 0 at hzero
    rwa [e.apply_symm_apply] at hzero

private theorem chart_restriction_injective (p : ℕ) (E : Type) [Field E]
    {X D : ESpace p E} (d : D ⟶ X) (U : Puncture p E d) (Q : PoleChart p E d U) :
    Function.Injective (sectionMap p E Q.puncture.map) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro s hs
  let Y := Q.space.left.obj
  let j := Q.puncture.map.left.hom.val
  let i := Q.divisorMap.left.hom.val
  let V : Opens Y.space := ⟨Set.range j.base, Q.puncture.open_embedding.isOpen_range⟩
  have hV : res Y.space (le_top (a := V)) s = 0 := by
    apply TopCat.Presheaf.section_ext Y.space.sheaf V
    intro x hx
    obtain ⟨y, rfl⟩ := hx
    have : IsIso (j.stalkMap y) := Q.puncture.stalk_iso y
    apply (ConcreteCategory.bijective_of_isIso (j.stalkMap y)).1
    change j.stalkMap y (Y.space.presheaf.germ V _ _ (res Y.space _ s)) =
      j.stalkMap y (Y.space.presheaf.germ V _ _ 0)
    rw [show Y.space.presheaf.germ V _ _ (res Y.space (le_top (a := V)) s) =
        Y.space.presheaf.germ ⊤ _ (by trivial) s from Y.space.presheaf.germ_res_apply _ _ _ _,
      LocallyRingedSpace.stalkMap_germ_apply, map_zero, map_zero]
    change Q.puncture.space.left.obj.space.presheaf.Γgerm y (sectionMap p E Q.puncture.map s) = 0
    rw [hs, map_zero]
  apply section_eq_zero_of_supported Q.model Y Q.model_same V Q.parameter s
    (parameter_isRegular p E d U Q) (isClosed_parameter_ideal p E d U Q) hV
  have ht : sectionMap p E Q.divisorMap Q.parameter = 0 := by
    change Q.parameter ∈ divisorKernel p E Q.divisorMap ⊤
    rw [divisorKernel_top p E d U Q]
    exact Ideal.subset_span (Set.mem_singleton _)
  intro c x hx
  have hxD : x ∈ Set.range i.base := by
    change x ∉ Set.range j.base at hx
    rw [show Set.range j.base = (Set.range i.base)ᶜ from Q.puncture.complement] at hx
    exact not_not.mp hx
  obtain ⟨y, rfl⟩ := hxD
  let a := Y.space.presheaf.Γgerm (i.base y) (c * Q.parameter + 1)
  have ha : i.stalkMap y a = 1 := by
    have hg := LocallyRingedSpace.stalkMap_germ_apply i ⊤ y (by trivial) (c * Q.parameter + 1)
    refine hg.trans ?_
    change Q.divisor.left.obj.space.presheaf.Γgerm y (sectionMap p E Q.divisorMap
      (c * Q.parameter + 1)) = 1
    simp [ht]
  refine ⟨(isUnit_map_iff (i.stalkMap y).hom a).mp (ha ▸ isUnit_one), ?_⟩
  apply (Q.divisorMap.left.hom.property.1 y a 1).mpr
  rw [map_one, ha]
  exact @ValuativeRel.vle_refl _ _ (Q.divisor.left.obj.valuation y) _

/-- Let $p$ be a prime, $E$ a field, $d : D → X$ a morphism of analytic adic spaces over $E$ and
$U$ a puncture of $d$, and assume that $d$ has a Cartier atlas (`CartierAtlas`). Let $Q$ be a pole
chart of $d$ (`PoleChart`) whose parameter $t$ restricts to a unit on the punctured chart of $Q$.
Then the restriction map from the finite-pole coefficient ring $\mathcal{O}(Q)[1/t]$ to the
global sections of the punctured chart is injective. -/
public theorem meromorphic_restriction_injective
    (p : ℕ) [Fact p.Prime] (E : Type) [Field E]
    {X D : ESpace p E} (d : D ⟶ X) (U : Puncture p E d)
    (A : CartierAtlas p E d U) (Q : PoleChart p E d U)
    (h : IsUnit (sectionMap p E Q.puncture.map Q.parameter)) :
    Function.Injective (puncturedMap p E d U Q h) := by
  let hu := punctured_parameter_unit p E d U A Q
  apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers Q.parameter)
    (puncturedMap p E d U Q hu)).2
  intro a b
  refine ⟨congrArg _, fun hab ↦ congrArg _ (chart_restriction_injective p E d U Q ?_)⟩
  simpa only [puncturedMap_coefficients] using hab

end WantedExt.AlgebraicGeometry.MeromorphicGroupFactorization
