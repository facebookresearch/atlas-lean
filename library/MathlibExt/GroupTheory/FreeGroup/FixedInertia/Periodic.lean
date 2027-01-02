/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeGroup.FixedInertia.Cocycles
import MathlibExt.GroupTheory.FreeGroup.FixedInertia.Partition
import MathlibExt.GroupTheory.FreeGroup.RoseSeparation
import Mathlib.RepresentationTheory.Tannaka
import Mathlib.Tactic.Group

/-!
# Crossed-map values on the periodic subgroup

In a group on a finite free basis, the paths spelling a finite family of words
visit finitely many right cosets of the periodic subgroup of an automorphism.
Iterates of the automorphism substitute different translates into the corresponding
edge increments. A finite group separates the translations needed for the partition
estimate, giving representations of arbitrarily small normalized defect on finite
subfamilies of a free basis of the periodic subgroup.
-/

noncomputable section

namespace FreeGroup.FixedInertia

variable {G I J K X T : Type} [Group G]

/-- An element fixed by `φ ^ n` is fixed by `φ ^ (n * k)` for every natural `k`,
by `MulAction.mem_fixedBy_zpow` for the automorphism group. -/
private theorem fix_multiple (φ : G ≃* G) {x : G} {n : ℕ} (h : (φ ^ n) x = x)
    (k : ℕ) : (φ ^ (n * k)) x = x := by
  rw [pow_mul, ← zpow_natCast]
  exact MulAction.mem_fixedBy_zpow (g := (φ ^ n : MulAut G)) (a := x) h k

/-- The subgroup of elements fixed by some strictly positive power of an automorphism. -/
@[expose] public def periodic (φ : G ≃* G) : Subgroup G where
  carrier := {x | ∃ n : ℕ, 0 < n ∧ (φ ^ n) x = x}
  one_mem' := ⟨1, Nat.one_pos, _root_.map_one _⟩
  mul_mem' := by
    rintro x y ⟨m, hm, hx⟩ ⟨n, hn, hy⟩
    refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
    rw [_root_.map_mul, fix_multiple φ hx, Nat.mul_comm, fix_multiple φ hy]
  inv_mem' := by
    rintro x ⟨m, hm, hx⟩
    exact ⟨m, hm, by rw [_root_.map_inv, hx]⟩

/-- A finite family in the periodic subgroup of an automorphism is fixed pointwise by
all multiples of one positive power. -/
public theorem common_period [Finite I] (φ : G ≃* G) (w : I → periodic φ) :
    ∃ M : ℕ, 0 < M ∧ ∀ k : ℕ, ∀ i, (φ ^ (M * k)) (w i).val = (w i).val := by
  let := Fintype.ofFinite I
  choose n hn hw using fun i => (w i).property
  refine ⟨∏ i, n i, Finset.prod_pos fun i _ => hn i, ?_⟩
  intro k i
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
  rw [hm, Nat.mul_assoc]
  exact fix_multiple φ (hw i) _

private theorem distinct_translates (φ : G ≃* G) {g h : G}
    (hne : g * h⁻¹ ∉ periodic φ) :
    Function.Injective (fun i : ℕ => (g⁻¹ * (φ ^ i) g) * (h⁻¹ * (φ ^ i) h)⁻¹) := by
  have he (i : ℕ) :
      (g⁻¹ * (φ ^ i) g) * (h⁻¹ * (φ ^ i) h)⁻¹ = g⁻¹ * (φ ^ i) (g * h⁻¹) * h := by
    rw [_root_.map_mul, _root_.map_inv]
    group
  have hi (i j : ℕ) (hij : i < j) : (φ ^ i) (g * h⁻¹) ≠ (φ ^ j) (g * h⁻¹) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
    intro e
    rw [add_assoc, pow_add] at e
    exact hne ⟨k + 1, Nat.succ_pos _, (φ ^ i).injective e.symm⟩
  intro i j e
  simp only [he] at e
  have h' := mul_left_cancel (mul_right_cancel e)
  exact le_antisymm (le_of_not_gt fun h => hi j i h h'.symm) (le_of_not_gt fun h => hi i j h h')

private theorem shifts [Finite T] (a : FreeGroupBasis J G) (φ : G ≃* G) (r : T → G)
    (hr : ∀ t s, t ≠ s → r t * (r s)⁻¹ ∉ periodic φ) {M : ℕ} (hM : 0 < M) (m : ℕ) :
    ∃ (X : Type) (_ : Group X) (_ : Fintype X) (q : G →* X) (U : Fin m → T → X),
      (∀ i t, U i t = q ((r t)⁻¹ * (φ ^ (M * i.val)) (r t))) ∧
      ∀ t s, t ≠ s → Function.Injective (fun i => U i t * (U i s)⁻¹) := by
  classical
  let u (i : Fin m) (t : T) := (r t)⁻¹ * (φ ^ (M * i.val)) (r t)
  let := a.isFreeGroup
  let := Fintype.ofFinite T
  let v (i : Fin m) (t s : T) := u i t * (u i s)⁻¹
  let B := (Finset.univ.image fun p : Fin m × Fin m × T × T =>
    let (i, j, t, s) := p
    v i t s * (v j t s)⁻¹).erase 1
  obtain ⟨X, inst, _, q, _, hq⟩ := RoseSeparation.common_quotient (⊥ : Subgroup G)
    (Subgroup.isMulFG_iff.mpr ⟨∅, by simp⟩) B
    (fun _ hg => (Finset.mem_erase.mp hg).1)
  refine ⟨X, inst, Fintype.ofFinite _, q, fun i t => q (u i t), fun _ _ => rfl, ?_⟩
  intro t s hts i j he
  have h : v i t s = v j t s := by
    by_contra hn
    apply hq (v i t s * (v j t s)⁻¹) (Finset.mem_erase.mpr
      ⟨mt mul_inv_eq_one.mp hn, Finset.mem_image.mpr ⟨(i, j, t, s), Finset.mem_univ _, rfl⟩⟩)
    refine ⟨1, Subgroup.one_mem _, ?_⟩
    have hv : q (v i t s) = q (v j t s) := by
      simpa only [_root_.map_mul, _root_.map_inv, v] using he
    rw [_root_.map_one, _root_.map_mul, _root_.map_inv, hv, mul_inv_cancel]
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left hM (distinct_translates φ (hr t s hts) h))

private theorem translated_bound [Fintype J] [Fintype T] [Group X] [Fintype X]
    {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {m : ℕ}
    (U : Fin m → T → X) (hm : 0 < m)
    (he : ∀ t s, t ≠ s → Function.Injective (fun i => U i t * (U i s)⁻¹))
    (B : (J × T × X → ℝ) →ₗ[ℝ] V) (hB : Function.Surjective B) (L : Submodule ℝ V)
    (h : ∀ i (z : J × X → ℝ), B (fun p => z (p.1, p.2.2 * U i p.2.1)) ∈ L) :
    (Module.finrank ℝ V - Module.finrank ℝ L) * m ≤
      (Fintype.card J * Fintype.card T * Fintype.card T) * Fintype.card X := by
  classical
  let f (i : Fin m) (p : J × T × X) := (p.1, p.2.2 * U i p.2.1)
  have hs (p : J × T × X) (i : Fin m) :
      (Finset.univ.filter fun q => f i q = f i p).card ≤ Fintype.card T := by
    rw [← Finset.card_univ]
    apply Finset.card_le_card_of_injOn (fun q => q.2.1) (fun q _ => Finset.mem_univ _)
    intro q hq r hr e
    have eq := (Finset.mem_filter.mp hq).2.trans (Finset.mem_filter.mp hr).2.symm
    change q.2.1 = r.2.1 at e
    have ex : q.2.2 * U i q.2.1 = r.2.2 * U i r.2.1 := congrArg Prod.snd eq
    rw [e] at ex
    exact Prod.ext (congrArg (Prod.fst (β := X)) eq) (Prod.ext e (mul_right_cancel ex))
  have hd (p q : J × T × X) (hpq : p ≠ q) (i j : Fin m)
      (hi : f i p = f i q) (hj : f j p = f j q) : i = j := by
    have ht : p.2.1 ≠ q.2.1 := by
      intro e
      have ex : p.2.2 * U i p.2.1 = q.2.2 * U i q.2.1 := congrArg Prod.snd hi
      rw [e] at ex
      exact hpq (Prod.ext (congrArg (Prod.fst (β := X)) hi) (Prod.ext e (mul_right_cancel ex)))
    have hx (b) (hb : f b p = f b q) : U b p.2.1 * (U b q.2.1)⁻¹ = p.2.2⁻¹ * q.2.2 := by
      have ex : p.2.2 * U b p.2.1 = q.2.2 * U b q.2.1 := congrArg Prod.snd hb
      apply mul_left_cancel (a := p.2.2)
      rw [← mul_assoc, ex]
      group
    exact he _ _ ht ((hx i hi).trans (hx j hj).symm)
  have hb := codim_le_of_partitions f _ hm hs hd B hB L h
  rw [Fintype.card_prod, Fintype.card_prod] at hb
  exact hb.trans_eq (by ac_rfl)

private theorem channels [DecidableEq G] [Finite I] (a : FreeGroupBasis J G) (H : Subgroup G)
    (b : FreeGroupBasis K H) (i : I ↪ K) (r : G → G) (h1 : r 1 = 1)
    (hr : ∀ g, g * (r g)⁻¹ ∈ H) (hc : ∀ g h, g * h⁻¹ ∈ H → r g = r h) :
    ∃ S : Finset G, ∀ (X : Type) [Group X] (q : G →* X),
      ∃ B : (J × ↥(S.image r) × X → ℝ) →ₗ[ℝ] (I → X → ℝ), Function.Surjective B ∧
        ∀ (ψ : G ≃* G), (∀ t, ψ (b (i t)) = (b (i t)).val) →
          (∀ g ∈ S, ψ (g * (r g)⁻¹) = g * (r g)⁻¹) → ∀ z : J × X → ℝ,
            B (fun p => z (p.1, p.2.2 * q (p.2.1.val⁻¹ * ψ p.2.1.val))) ∈
              values (TannakaDuality.FiniteGroup.rightRegular.comp q)
                (fun t => (b (i t)).val) := by
  classical
  let w (t : I) := (b (i t)).val
  obtain ⟨S, hS⟩ := finite_trace a w
  refine ⟨S, ?_⟩
  intro X _ q
  let ρ : Representation ℝ G (X → ℝ) := TannakaDuality.FiniteGroup.rightRegular.comp q
  let R := S.image r
  let Z := J × ↥R × X → ℝ
  let A (g : G) (j : J) : Z →ₗ[ℝ] (X → ℝ) :=
    if h : r g ∈ R then
      (ρ g).comp (LinearMap.pi fun x => LinearMap.proj (j, ⟨r g, h⟩, x))
    else 0
  have hA (g) (hg : g ∈ S) (j) (z : Z) :
      A g j z = ρ g (fun x => z (j, ⟨r g, Finset.mem_image_of_mem r hg⟩, x)) := by
    rw [show A g j = _ from dite_eq_left (show r g ∈ R from Finset.mem_image_of_mem r hg)]
    rfl
  obtain ⟨B, hB⟩ := hS Z (X → ℝ) A
  refine ⟨B, ?_, ?_⟩
  · intro v
    have hv : v ∈ values (ρ.comp H.subtype) (fun t => b (i t)) := by
      rw [values_basis]
      exact Submodule.mem_top
    obtain ⟨c, hc', hv'⟩ := hv
    obtain ⟨d, hd, hd', he⟩ := extend_crossed H ρ r h1 hr hc c hc'
    let z : Z := fun p => ρ p.2.1.val⁻¹ (d (p.2.1.val * a p.1)) p.2.2
    refine ⟨z, funext fun t => ?_⟩
    have hstep (g) (hg : g ∈ S) (j) (_ : g * a j ∈ S) :
        d (g * a j) = d g + A g j z := by
      rw [hA g hg]
      exact he g (a j)
    exact (hB z d hd hstep t).symm.trans ((hd' _).trans (hv' t))
  · intro ψ hψ hp z
    obtain ⟨d, hd, hz⟩ := exists_crossed (a.map ψ) ρ (fun j x => z (j, x))
    let u : Z := fun p => z (p.1, p.2.2 * q (p.2.1.val⁻¹ * ψ p.2.1.val))
    have hstep (g) (hg : g ∈ S) (j) (_ : g * a j ∈ S) :
        d (ψ (g * a j)) = d (ψ g) + A g j u := by
      have he : ψ g = g * ((r g)⁻¹ * ψ (r g)) := by
        have h := hp g hg
        rw [_root_.map_mul, _root_.map_inv] at h
        rw [← mul_assoc, ← h]
        group
      rw [_root_.map_mul, hd, hA g hg, ← FreeGroupBasis.map_apply, hz, he,
        _root_.map_mul, mul_apply_eq_comp]
      rfl
    refine ⟨d, hd, fun t => ?_⟩
    have h0 : d (ψ 1) = 0 := by simpa using hd 1 1
    exact (congrArg d (hψ t)).symm.trans (hB u (d ∘ ψ) h0 hstep t)

/-- Let a group have a finite free basis and let `φ` be an automorphism. On every
finite subfamily of a free basis of its periodic subgroup, the ambient group has
finite-dimensional real representations of arbitrarily small normalized defect.
Explicitly, for every natural `k` some representation has dimension strictly greater
than `k` times the codimension of its crossed-map values on the subfamily. -/
public theorem periodic_smallDefect [Finite J] [Finite I] (a : FreeGroupBasis J G)
    (φ : G ≃* G) (b : FreeGroupBasis K (periodic φ)) (i : I ↪ K) :
    SmallDefect (fun t => (b (i t)).val) := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  obtain ⟨r, h1, hr, hc⟩ := right_representatives (periodic φ)
  obtain ⟨S, hS⟩ := channels a (periodic φ) b i r h1 hr hc
  let T := S.image r
  have ht (x : T) : r x = x.val := by
    obtain ⟨g, _, hg⟩ := Finset.mem_image.mp x.property
    rw [← hg]
    exact (hc g (r g) (hr g)).symm
  have hs (x y : T) (h : x ≠ y) : x.val * y.val⁻¹ ∉ periodic φ :=
    fun e => h (Subtype.ext ((ht x).symm.trans ((hc _ _ e).trans (ht y))))
  let w : I ⊕ ↥S → periodic φ :=
    Sum.elim (fun t => b (i t)) (fun g => ⟨g.val * (r g.val)⁻¹, hr g.val⟩)
  obtain ⟨M, hM, hp⟩ := common_period φ w
  intro k
  let c := Fintype.card J * Fintype.card ↥T * Fintype.card ↥T
  let m := c * k + 1
  obtain ⟨X, inst, fint, q, U, hU, he⟩ := shifts a φ (fun x : T => x.val) hs hM m
  obtain ⟨B, hB, h⟩ := hS X q
  let ρ : Representation ℝ G (X → ℝ) := TannakaDuality.FiniteGroup.rightRegular.comp q
  let v (t : I) := (b (i t)).val
  refine ⟨X, fint, ρ, ?_⟩
  have hb : defect ρ v * m ≤ c * Fintype.card X := by
    apply translated_bound U (Nat.succ_pos _) he B hB
    intro j z
    simp only [hU]
    exact h (φ ^ (M * j.val)) (fun t => hp j.val (.inl t))
      (fun g hg => hp j.val (.inr ⟨g, hg⟩)) z
  apply Nat.lt_of_mul_lt_mul_right (a := m)
  calc
    defect ρ v * k * m = defect ρ v * m * k := by ac_rfl
    _ ≤ c * Fintype.card X * k := Nat.mul_le_mul_right _ hb
    _ = Fintype.card X * (c * k) := by ac_rfl
    _ < Fintype.card X * m := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) Fintype.card_pos

end FreeGroup.FixedInertia
