/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.OrbitSeries.HyperplaneForms
import Mathlib.Tactic.Ring

/-!
# Separating rows on and off a hyperplane

Group the rows by their restrictions to the hyperplane. Within a block each nonzero
coordinate difference is a scalar multiple of the hyperplane equation. Across blocks
there is a coordinate difference not divisible by that equation. Products of the latter
isolate a block; a diagonal polynomial identity then makes the multiplier scalar.
-/

@[expose] public noncomputable section

namespace MathlibExt.OrbitSeries

open MvPolynomial

variable {p n : ℕ} [Fact p.Prime] {G : Subgroup (GL (Fin n) (ZMod p))}
local notation "K" => ZMod p
local notation "S" => MvPolynomial (Fin n) (ZMod p)
local notation "Gr" => Subgroup (GL (Fin n) (ZMod p))

namespace Plane

/-- The restrictions to `W` of the matrices of `G`, indexing the blocks of rows. -/
def Block (W : Plane p n) (G : Gr) :=
  Set.range (fun g : G => fun v : W.val => g.val.val.mulVec v.val)

/-- The block of a matrix is determined by its action on every vector of `W`. -/
def block (W : Plane p n) (g : G) : W.Block G :=
  ⟨fun v => g.val.val.mulVec v.val, g, rfl⟩

/-- Every block is represented by a subgroup element, by `Set.rangeFactorization_surjective`. -/
theorem onto (W : Plane p n) (G : Gr) : Function.Surjective (W.block (G := G)) := by
  exact Set.rangeFactorization_surjective
    (f := fun g : G => fun v : W.val => g.val.val.mulVec v.val)

/-- The restrictions form a finite range over the prime field, by `Finite.Set.finite_range`. -/
instance finiteBlock (W : Plane p n) (G : Gr) : Finite (W.Block G) := by
  unfold Block
  infer_instance

/-- Equal blocks mean pointwise equality of the two actions on `W`, by
`Set.rangeFactorization_eq_rangeFactorization_iff` and function extensionality. -/
theorem block_eq (W : Plane p n) (g h : G) : W.block g = W.block h ↔
    ∀ v ∈ W.val, g.val.val.mulVec v = h.val.val.mulVec v := by
  exact (Set.rangeFactorization_eq_rangeFactorization_iff
    (f := fun k : G => fun v : W.val => k.val.val.mulVec v.val) g h).trans
    (by simp only [funext_iff, Subtype.forall])

/-- The tuples that agree, separately on each block, with an element of the column span. -/
def splitSpan (W : Plane p n) (G : Gr) : Submodule S (G → S) where
  carrier := {v | ∀ i : W.Block G, ∃ w ∈ columnSpan G, ∀ g, W.block g = i → v g = w g}
  zero_mem' := fun _ => ⟨0, Submodule.zero_mem _, fun _ _ => rfl⟩
  add_mem' := by
    intro v w hv hw i
    obtain ⟨a, ha, he⟩ := hv i
    obtain ⟨b, hb, hf⟩ := hw i
    exact ⟨a + b, Submodule.add_mem _ ha hb, fun g hg => congrArg₂ (· + ·) (he g hg) (hf g hg)⟩
  smul_mem' := by
    intro r v hv i
    obtain ⟨a, ha, he⟩ := hv i
    exact ⟨r • a, Submodule.smul_mem _ r ha, fun g hg => congrArg (r * ·) (he g hg)⟩

/-- The full column span embeds in the space obtained by separating the blocks. -/
theorem le_splitSpan (W : Plane p n) (G : Gr) : columnSpan G ≤ W.splitSpan G :=
  fun v hv _ => ⟨v, hv, fun _ _ => rfl⟩

private theorem diff_hom (g h : G) (i : Fin n) :
    (substBy g (X i) - substBy h (X i)).IsHomogeneous 1 :=
  (substBy_homogeneous g (isHomogeneous_X _ i)).sub (substBy_homogeneous h (isHomogeneous_X _ i))

private theorem same_diff (W : Plane p n) {g h : G} (e : W.block g = W.block h)
    (i : Fin n) (hi : substBy g (X i) ≠ substBy h (X i)) :
    substBy g (X i) - substBy h (X i) ∣ W.equation := by
  obtain ⟨c, hc⟩ := W.proportional (diff_hom g h i) (by
    intro v hv
    rw [map_sub, eval_substBy, eval_substBy, (W.block_eq g h).mp e v hv, sub_self])
  have hn : c ≠ 0 := by
    rintro rfl
    exact hi (sub_eq_zero.mp (by simpa using hc))
  rw [hc]
  exact ⟨C c⁻¹, by rw [mul_right_comm, ← map_mul, mul_inv_cancel₀ hn, map_one, one_mul]⟩

private theorem other_diff (W : Plane p n) {g h : G} (e : W.block g ≠ W.block h) :
    ∃ i : Fin n, ∀ y : G, W.block y = W.block g →
      ¬ W.equation ∣ substBy y (X i) - substBy h (X i) := by
  rw [Ne, W.block_eq] at e
  push Not at e
  obtain ⟨v, hv, hn⟩ := e
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  refine ⟨i, fun y hy hd => hi ?_⟩
  have he := (W.dvd_iff (diff_hom y h i)).mp hd v hv
  rwa [map_sub, eval_substBy, eval_substBy, eval_X, eval_X, (W.block_eq y g).mp hy v hv,
    sub_eq_zero] at he

private theorem cut (g : G) (s : Finset G) (hs : ∀ h ∈ s, h ≠ g) :
    ∃ z ∈ columnSpan G, (∀ h ∈ s, z h = 0) ∧
      ∀ l : S, (∀ h ∈ s, ∀ i : Fin n, substBy g (X i) ≠ substBy h (X i) →
        substBy g (X i) - substBy h (X i) ∣ l) → z g ∣ l ^ s.card := by
  classical
  have hone : (1 : G → S) ∈ columnSpan G := by simpa using column_mem G 1
  induction s using Finset.induction_on with
  | empty => exact ⟨1, hone, by simp, by simp⟩
  | @insert h s he ih =>
    obtain ⟨i, hi⟩ := exists_separator (Ne.symm (hs h (Finset.mem_insert_self ..)))
    obtain ⟨v, hv, hz, hd⟩ := ih fun k hk => hs k (Finset.mem_insert_of_mem hk)
    let w := column G (X i) - substBy h (X i) • (1 : G → S)
    have ew (k : G) : w k = substBy k (X i) - substBy h (X i) := by
      simp [w, column]
    have hw : w ∈ columnSpan G := Submodule.sub_mem _ (column_mem _ _)
      (Submodule.smul_mem _ _ hone)
    refine ⟨w * v, columnSpan_mul hw hv, ?_, ?_⟩
    · intro k hk
      rw [Pi.mul_apply, ew]
      rcases Finset.mem_insert.mp hk with rfl | hk
      · rw [sub_self, zero_mul]
      · rw [hz k hk, mul_zero]
    · intro l hl
      rw [Pi.mul_apply, ew, Finset.card_insert_of_notMem he, pow_succ']
      exact mul_dvd_mul (hl h (Finset.mem_insert_self ..) i hi)
        (hd l fun k hk => hl k (Finset.mem_insert_of_mem hk))

private theorem diagonal_cut {R I : Type*} [CommRing R] (L : Submodule R (I → R)) (z v : I → R)
    (hz : ∀ u ∈ L, z * u ∈ L) (hv : z * v ∈ L) (s : Finset I)
    (hs : ∀ i, i ∉ s → v i = 0) : (∏ i ∈ s, z i) • v ∈ L := by
  classical
  let e (i : I) : I → R := algebraMap R (I → R) (z i) - z
  have he (t : Finset I) : (∏ i ∈ t, e i) * v - (∏ i ∈ t, z i) • v ∈ L := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      have hh := L.sub_mem (L.smul_mem (z i) ih) (hz _ ih)
      have hx := L.smul_mem (∏ j ∈ t, z j) hv
      convert L.sub_mem hh hx using 1
      ext j
      simp [e, mul_comm, mul_left_comm]
      ring
  have h0 : (∏ i ∈ s, e i) * v = 0 := by
    funext i
    rw [Pi.mul_apply, Pi.zero_apply, Finset.prod_apply]
    by_cases hi : i ∈ s
    · exact mul_eq_zero_of_left (Finset.prod_eq_zero hi (by simp [e])) _
    · rw [hs i hi, mul_zero]
  simpa [h0] using he s

private theorem scalar_all (U : Submodule S (G → S)) (a : S)
    (h : ∀ g, ∃ z ∈ U, ∀ y, z y = if y = g then a else 0) (v : G → S) : a • v ∈ U := by
  let _ := Fintype.ofFinite G
  choose z hz he using h
  have eq : a • v = ∑ g, v g • z g := by
    funext y
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem y (Finset.mem_univ _)]
    · simp [he, mul_comm]
    · intro g _ hg
      simp [he, Ne.symm hg]
  rw [eq]
  exact U.sum_mem fun i _ => U.smul_mem _ (hz i)

/-- For a matrix subgroup `G` and hyperplane `W` over the prime field, multiplying any
polynomial tuple indexed by `G` by `W.equation ^ |G|` puts it in `W.splitSpan G`. -/
theorem power_mem [Fintype G] (W : Plane p n) (v : G → S) :
    W.equation ^ Fintype.card G • v ∈ W.splitSpan G := by
  classical
  apply scalar_all
  intro g
  let s := Finset.univ.filter fun h : G => h ≠ g ∧ W.block h = W.block g
  obtain ⟨z, hz, hz', hdiv⟩ := cut g s fun h hh => (Finset.mem_filter.mp hh).2.1
  have hd : z g ∣ W.equation ^ Fintype.card G :=
    (hdiv W.equation fun h hh => W.same_diff (Finset.mem_filter.mp hh).2.2.symm).trans
      (pow_dvd_pow _ (Finset.card_le_univ s))
  obtain ⟨a, ha⟩ := hd
  refine ⟨fun y => if y = g then W.equation ^ Fintype.card G else 0, ?_, fun y => rfl⟩
  intro i
  by_cases e : i = W.block g
  · subst i
    refine ⟨a • z, Submodule.smul_mem _ _ hz, fun y hy => ?_⟩
    by_cases h : y = g
    · subst y; simp [ha, mul_comm]
    · have hm : y ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hy⟩
      simp [h, hz' y hm]
  · refine ⟨0, Submodule.zero_mem _, fun y hy => ?_⟩
    have h : y ≠ g := by rintro rfl; exact e hy.symm
    simp [h]

/-- For a matrix subgroup `G` over the prime field, multiplying any polynomial tuple indexed
by `G` by the product of `W.equation ^ |G|` over all hyperplanes `W` puts it in `columnSpan G`. -/
theorem product_mem [Fintype G] [Fintype (Plane p n)] (v : G → S) :
    (∏ W : Plane p n, W.equation ^ Fintype.card G) • v ∈ columnSpan G := by
  classical
  apply scalar_all
  intro g
  let s := Finset.univ.erase g
  obtain ⟨z, hz, hz', hdiv⟩ := cut g s fun h hh => (Finset.mem_erase.mp hh).1
  let L := ∏ W : Plane p n, W.equation
  have hd : z g ∣ L ^ s.card := by
    apply hdiv
    intro h _ i hi
    obtain ⟨W, c, hc, he⟩ := of_linear (diff_hom g h i) (sub_ne_zero.mpr hi)
    rw [he]
    have hu : IsUnit (C c : S) := (isUnit_iff_ne_zero.mpr hc).map C
    have hW : C c * W.equation ∣ 1 * W.equation := mul_dvd_mul hu.dvd dvd_rfl
    rw [one_mul] at hW
    exact hW.trans (Finset.dvd_prod_of_mem equation (Finset.mem_univ W))
  obtain ⟨a, ha⟩ := hd.trans (pow_dvd_pow L (Finset.card_le_univ s))
  refine ⟨a • z, Submodule.smul_mem _ _ hz, fun y => ?_⟩
  by_cases he : y = g
  · subst y
    rw [ite_eq_left rfl, Finset.prod_pow, ha, Pi.smul_apply, smul_eq_mul, mul_comm]
  · simp [he, hz' y (Finset.mem_erase.mpr ⟨he, Finset.mem_univ _⟩)]

private theorem isolate_block (W : Plane p n) (g : G) :
    ∃ z ∈ columnSpan G, ∃ d : ℕ, (∀ h : G, (z h).IsHomogeneous d) ∧
      (∀ h, W.block h ≠ W.block g → z h = 0) ∧
      ∀ h, W.block h = W.block g → ¬ W.equation ∣ z h := by
  classical
  have aux (s : Finset G) (hs : ∀ h ∈ s, W.block h ≠ W.block g) :
      ∃ z ∈ columnSpan G, (∀ h, (z h).IsHomogeneous s.card) ∧ (∀ h ∈ s, z h = 0) ∧
        ∀ h, W.block h = W.block g → ¬ W.equation ∣ z h := by
    have hone : (1 : G → S) ∈ columnSpan G := by simpa using column_mem G 1
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨1, hone, fun _ => isHomogeneous_one _ _, by simp,
        fun _ _ => W.prime.irreducible.not_dvd_one⟩
    | @insert h s hn ih =>
      obtain ⟨i, hi⟩ := W.other_diff (Ne.symm (hs h (Finset.mem_insert_self ..)))
      obtain ⟨v, hv, hh, hz, hd⟩ := ih fun k hk => hs k (Finset.mem_insert_of_mem hk)
      let w := column G (X i) - substBy h (X i) • (1 : G → S)
      have ew (k : G) : w k = substBy k (X i) - substBy h (X i) := by simp [w, column]
      have hw : w ∈ columnSpan G := Submodule.sub_mem _ (column_mem _ _)
        (Submodule.smul_mem _ _ hone)
      refine ⟨v * w, columnSpan_mul hv hw, ?_, ?_, ?_⟩
      · intro k
        rw [Pi.mul_apply, ew, Finset.card_insert_of_notMem hn]
        exact (hh k).mul (diff_hom k h i)
      · intro k hk
        rw [Pi.mul_apply, ew]
        rcases Finset.mem_insert.mp hk with rfl | hk
        · rw [sub_self, mul_zero]
        · rw [hz k hk, zero_mul]
      · intro k hk hdiv
        exact (W.prime.dvd_or_dvd hdiv).elim (hd k hk) (by rw [ew]; exact hi k hk)
  let _ := Fintype.ofFinite G
  let s := Finset.univ.filter fun h => W.block h ≠ W.block g
  obtain ⟨v, hv, hh, hz, hd⟩ := aux s fun _ hm => (Finset.mem_filter.mp hm).2
  exact ⟨v, hv, _, hh, fun h he => hz h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩), hd⟩

private theorem scalar_block (W : Plane p n) (i : W.Block G) :
    ∃ (a : S) (d : ℕ), a.IsHomogeneous d ∧ ¬ W.equation ∣ a ∧
      ∀ v ∈ W.splitSpan G, (∀ g, W.block g ≠ i → v g = 0) → a • v ∈ columnSpan G := by
  classical
  obtain ⟨g, rfl⟩ := W.onto G i
  obtain ⟨z, hz, d, hd, h0, hn⟩ := W.isolate_block g
  let _ := Fintype.ofFinite G
  let s := Finset.univ.filter fun y => W.block y = W.block g
  refine ⟨∏ y ∈ s, z y, ∑ _y ∈ s, d, IsHomogeneous.prod s z (fun _ => d) (fun y _ => hd y),
    ?_, ?_⟩
  · intro h
    obtain ⟨j, hj, hdiv⟩ := (W.prime.dvd_finsetProd_iff z).mp h
    exact hn j (Finset.mem_filter.mp hj).2 hdiv
  · intro v hv hv0
    obtain ⟨w, hw, he⟩ := hv (W.block g)
    have eq : z * v = z * w := by
      funext y
      by_cases h : W.block y = W.block g
      · rw [Pi.mul_apply, Pi.mul_apply, he y h]
      · simp [h0 y h]
    refine diagonal_cut _ z v (fun _ => columnSpan_mul hz) (eq.symm ▸ columnSpan_mul hz hw) s ?_
    intro y hy
    exact hv0 y fun hh => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)

/-- For a hyperplane `W` and a matrix subgroup `G` over the prime field, there exist a
polynomial `a` and a degree `d` such that `a` is homogeneous of degree `d`, is not divisible
by the equation of `W` and sends every element of `W.splitSpan G` into `columnSpan G`
by scalar multiplication. -/
theorem clear_blocks (W : Plane p n) (G : Gr) :
    ∃ (a : S) (d : ℕ), a.IsHomogeneous d ∧ ¬ W.equation ∣ a ∧
      ∀ v ∈ W.splitSpan G, a • v ∈ columnSpan G := by
  classical
  let _ := Fintype.ofFinite (W.Block G)
  choose a d ha hn hc using W.scalar_block (G := G)
  refine ⟨∏ i, a i, ∑ i, d i, IsHomogeneous.prod _ _ _ fun i _ => ha i, ?_, ?_⟩
  · intro h
    obtain ⟨i, _, hi⟩ := (W.prime.dvd_finsetProd_iff a).mp h
    exact hn i hi
  intro v hv
  let part (i : W.Block G) (g : G) := if W.block g = i then v g else 0
  have eq : v = ∑ i, part i := by funext g; simp [part, Finset.sum_apply]
  rw [eq, Finset.smul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  have hp : part i ∈ W.splitSpan G := by
    intro j
    by_cases e : j = i
    · obtain ⟨w, hw, he⟩ := hv j
      exact ⟨w, hw, fun g hg => by simpa [part, hg, e] using he g hg⟩
    · exact ⟨0, Submodule.zero_mem _, fun g hg => by simp [part, hg, e]⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_smul]
  exact Submodule.smul_mem _ _ (hc i _ hp (fun g hg => by simp [part, hg]))

end Plane

end MathlibExt.OrbitSeries
