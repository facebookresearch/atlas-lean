/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import MathlibExt.Geometry.CATZeroSpaceSharedDefs
import MathlibExt.GroupTheory.FreeGroupHyperbolic
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Data.Set.Finite.List
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.Schreier
import Mathlib.RingTheory.Finiteness.Nakayama

/-!
# A CAT(0) group whose direct powers have bounded rank

This file proves that the conjecture `rank(Gⁿ) → ∞` fails for some nontrivial group acting
geometrically on a proper CAT(0) space.

The known examples are the simple groups of Burger and Mozes. The proof here does not use them, nor
any simplicity theorem: it works with an explicit complete square complex with one vertex, seven
horizontal loops, five vertical loops and 35 squares, whose fundamental group `Γ` acts simply
transitively on the vertices of a product of two trees.

* *Collapse.* Three copies of the Aleshin automaton among the squares show, by induction on the
  order, that in every quotient of `Γ` where the vertical loop `p` has finite order, three pairs of
  horizontal loops differ by the same element. The other squares then force all horizontal loops to
  have the same image `α`, and all vertical loops the same image `β`, with `α * α = β * β = 1`.
  Hence `p ^ 2` and `p ^ (2 * k)` have the same normal closure `N` for every `k > 0`, and `N` has
  finite index in `Γ`.
* *Bounded rank.* It follows that `N` is perfect. For representatives `τ` of `Γ / N`, the tuples
  `(τ * p ^ (2 * i) * τ⁻¹)` for `i < n`, together with the diagonal copies of a finite generating
  set of `N`, generate `Nⁿ`, by a commutator argument on pairs of coordinates.
* *Geometry.* A finite-rank free group with its free-basis word metric is zero-hyperbolic with
  finite vertex balls, so the points of the segments joining its elements form a proper geodesic
  space with the four-point condition, its tree. The
  Euclidean product of the trees of the free groups on seven and five generators is a proper
  CAT(0) space, on which `Γ`, and so `N`, acts geometrically.

## Main definitions

* `MathlibExt.GroupTheory.CATZeroGroupBoundedPowerRankAMR10Problem0117Wanted.`
  `catZeroGroupWithBoundedPowerRank`: some nontrivial group acting geometrically on a proper CAT(0)
  space has direct powers of bounded rank.

## Main results

* `MathlibExt.GroupTheory.CATZeroGroupBoundedPowerRankAMR10Problem0117Wanted.`
  `catZeroGroupWithBoundedPowerRank_holds`: such a group exists.

Source: M. Bestvina, Questions in Geometric Group Theory (updated July 2004), Q 1.17 (Dani Wise),
https://www.math.utah.edu/~bestvina/eprints/questions-updated.pdf. UnsolvedMath record UM-01100117
(`AMR-010-0117`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.CATZeroGroupBoundedPowerRankAMR10Problem0117Wanted

open MathlibExt.Geometry.CATZeroSpaceShared

/-- Wise's question (Bestvina Q 1.17), existence part: some nontrivial group `G` acting
geometrically on a proper CAT(0) space `X` (by isometries, `IsIsometricSMul`; properly
discontinuously, `ProperlyDiscontinuousSMul`; and cocompactly) has `rank(Gⁿ)` bounded independently
of `n`, so the conjecture `rank(Gⁿ) → ∞` of Q 1.16 fails for it. -/
def catZeroGroupWithBoundedPowerRank : Prop :=
  ∃ (G : Type) (_ : Group G) (X : Type) (_ : MetricSpace X) (_ : ProperSpace X)
      (_ : MulAction G X),
    IsCATZero X ∧ IsIsometricSMul G X ∧ ProperlyDiscontinuousSMul G X ∧
      (∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ g : G, x ∈ (fun y => g • y) '' K) ∧ Nontrivial G ∧
      ∃ C : ℕ, ∀ n : ℕ, ∃ s : Finset (Fin n → G),
        s.card ≤ C ∧ Subgroup.closure (s : Set (Fin n → G)) = ⊤

end MathlibExt.GroupTheory.CATZeroGroupBoundedPowerRankAMR10Problem0117Wanted

end

namespace MathlibExt.GroupTheory.CATZeroGroupBoundedPowerRankAMR10Problem0117Wanted

open MathlibExt.Geometry.CATZeroSpaceShared

/-! ### Bounded rank of direct powers -/

section PowerRank

variable {N : Type*} [Group N]

/-- A finitely generated group whose abelianization is divisible is perfect. -/
private theorem commutator_eq_top_of_divisible [Group.FG N]
    (h : ∀ k : ℕ, 0 < k → ∀ a : Group.Abelianization N, ∃ b, b ^ k = a) : commutator N = ⊤ := by
  have hfin : Module.Finite ℤ (Additive (Group.Abelianization N)) := by
    have : Group.FG (Group.Abelianization N) :=
      Group.fg_of_surjective (f := Group.Abelianization.of) QuotientGroup.mk_surjective
    exact Module.Finite.iff_addGroup_fg.2 (GroupFG.iff_add_fg.1 this)
  have hle : (⊤ : Submodule ℤ (Additive (Group.Abelianization N))) ≤ Ideal.span {(2 : ℤ)} • ⊤ := by
    intro a _
    obtain ⟨b, hb⟩ := h 2 two_pos a.toMul
    have hab : a = (2 : ℤ) • Additive.ofMul b := by
      apply Additive.toMul.injective
      rw [← hb, toMul_zsmul, toMul_ofMul, zpow_ofNat]
    rw [hab]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self 2) trivial
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    _ _ hfin.fg_top hle
  have hrne : r ≠ 0 := by
    rintro rfl
    rw [Ideal.mem_span_singleton] at hr
    omega
  have hall (a : Group.Abelianization N) : a = 1 := by
    obtain ⟨b, hb⟩ := h r.natAbs (Int.natAbs_pos.2 hrne) a
    have hz : r • Additive.ofMul b = 0 := hr0 _ trivial
    have hz' : b ^ r = 1 := hz
    rw [← hb]
    rcases Int.natAbs_eq r with he | he
    · rw [he, zpow_natCast] at hz'
      exact hz'
    · rw [he, zpow_neg, zpow_natCast, inv_eq_one] at hz'
      exact hz'
  refine eq_top_iff.2 fun g _ => ?_
  exact (QuotientGroup.eq_one_iff g).1 (hall (Group.Abelianization.of g))

/-- Let `N` be a perfect group generated by a finite set `S`, and let `v τ`, for `τ` in a finite
type `T`, be sequences in `N` such that for all `i < j` the elements `(v τ i)⁻¹ * v τ j` normally
generate `N`. Then the diagonal copy of `S` and the tuples `(v τ 0, v τ 1, …)` generate every
direct power of `N`. -/
private theorem exists_finset_closure_pi_eq_top (hN : commutator N = ⊤) {S : Finset N}
    (hS : Subgroup.closure (S : Set N) = ⊤) {T : Type*} [Fintype T] (v : T → ℕ → N)
    (hv : ∀ i j, i < j → Subgroup.normalClosure (Set.range fun τ => (v τ i)⁻¹ * v τ j) = ⊤)
    (n : ℕ) : ∃ s : Finset (Fin n → N), s.card ≤ S.card + Fintype.card T ∧
      Subgroup.closure (s : Set (Fin n → N)) = ⊤ := by
  classical
  let diag : N →* (Fin n → N) := MonoidHom.pi fun _ => MonoidHom.id N
  let tup : T → Fin n → N := fun τ i => v τ i
  refine ⟨S.image diag ∪ Finset.univ.image tup, ?_, ?_⟩
  · exact (Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le Finset.card_image_le)
  set H := Subgroup.closure ((S.image diag ∪ Finset.univ.image tup : Finset _) :
    Set (Fin n → N)) with hH
  have hdiag (g : N) : diag g ∈ H := by
    have : (⊤ : Subgroup N) ≤ H.comap diag := by
      rw [← hS, Subgroup.closure_le]
      intro x hx
      exact Subgroup.subset_closure (by simpa using Or.inl ⟨x, hx, rfl⟩)
    exact this trivial
  have htup (τ : T) : tup τ ∈ H := Subgroup.subset_closure (by simp)
  -- `K I j` consists of the `j`-th coordinates of the elements of `H` that are trivial on `I`.
  let K (I : Finset (Fin n)) (j : Fin n) : Subgroup N :=
    (H ⊓ Subgroup.pi (I : Set (Fin n)) fun _ => ⊥).map (Pi.evalMonoidHom _ j)
  have mem_K (I : Finset (Fin n)) (j : Fin n) (g : N) :
      g ∈ K I j ↔ ∃ f ∈ H, (∀ i ∈ I, f i = 1) ∧ f j = g := by
    simp [K, Subgroup.mem_pi, and_assoc]
  have pair (i j : Fin n) (hij : i ≠ j) : K {i} j = ⊤ := by
    have : (K {i} j).Normal := by
      refine ⟨fun g hg x => ?_⟩
      obtain ⟨f, hf, hfi, rfl⟩ := (mem_K _ _ _).1 hg
      refine (mem_K _ _ _).2 ⟨diag x * f * (diag x)⁻¹,
        H.mul_mem (H.mul_mem (hdiag x) hf) (H.inv_mem (hdiag x)), ?_, rfl⟩
      intro l hl
      simp [hfi l hl]
    have key (τ : T) : (v τ i)⁻¹ * v τ j ∈ K {i} j := by
      refine (mem_K _ _ _).2 ⟨(diag (v τ i))⁻¹ * tup τ,
        H.mul_mem (H.inv_mem (hdiag _)) (htup τ), ?_, rfl⟩
      intro l hl
      rw [Finset.mem_singleton.1 hl]
      exact inv_mul_cancel (v τ i)
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h) : (i : ℕ) ≠ j) with h | h
    · rw [eq_top_iff, ← hv i j h]
      apply Subgroup.normalClosure_le_normal
      rintro _ ⟨τ, rfl⟩
      exact key τ
    · rw [eq_top_iff, ← hv j i h]
      apply Subgroup.normalClosure_le_normal
      rintro _ ⟨τ, rfl⟩
      simpa using (K {i} j).inv_mem (key τ)
  have all (I : Finset (Fin n)) (j : Fin n) : j ∉ I → K I j = ⊤ := by
    induction I using Finset.induction_on with
    | empty =>
      intro _
      exact eq_top_iff.2 fun g _ => (mem_K _ _ _).2 ⟨diag g, hdiag g, by simp, rfl⟩
    | insert i I hi ih =>
      intro hj
      rw [Finset.mem_insert, not_or] at hj
      rw [eq_top_iff, ← hN, commutator_def, Subgroup.commutator_le]
      intro a _ b _
      obtain ⟨f, hf, hf1, rfl⟩ := (mem_K I j a).1 (by rw [ih hj.2]; trivial)
      obtain ⟨g, hg, hg1, rfl⟩ := (mem_K {i} j b).1 (by rw [pair i j (Ne.symm hj.1)]; trivial)
      refine (mem_K _ _ _).2 ⟨f * g * f⁻¹ * g⁻¹, ?_, ?_, rfl⟩
      · exact H.mul_mem (H.mul_mem (H.mul_mem hf hg) (H.inv_mem hf)) (H.inv_mem hg)
      · intro l hl
        rcases Finset.mem_insert.1 hl with rfl | hl
        · simp [hg1 l (Finset.mem_singleton_self l)]
        · simp [hf1 l hl]
  refine eq_top_iff.2 fun f _ => Subgroup.pi_mem_of_mulSingle_mem f fun j => ?_
  obtain ⟨g, hg, hg1, hgj⟩ := (mem_K (Finset.univ.erase j) j (f j)).1
    (by rw [all _ _ (Finset.notMem_erase j _)]; trivial)
  convert hg using 1
  funext l
  by_cases hl : l = j
  · subst hl
    simp [hgj]
  · rw [Pi.mulSingle_eq_of_ne hl, hg1 l (by simp [hl])]

end PowerRank

/-! ### Torsion quotients of the square complex group -/

section Collapse

variable {Q : Type*} [Group Q]

/-- **Sections of odd and even elements.** Suppose `p`, `q`, `r` act on the pairs `x i`, `y i` by
the relations of the Aleshin automaton. For `(g, e)` in the subgroup generated by `(p, 1)`,
`(q, 1)`, `(r, 0)`, the element `g` fixes each `x i` and `y i` when `e` is trivial and swaps `x i`
with `y i` otherwise, with sections `g₀`, `g₁` independent of `i` whose parities add up to `e`. -/
private theorem exists_sections {ι : Type*} {x y : ι → Q} {p q r : Q}
    (hpx : ∀ i, p * x i = y i * q) (hpy : ∀ i, p * y i = x i * r)
    (hqx : ∀ i, q * x i = y i * r) (hqy : ∀ i, q * y i = x i * q)
    (hrx : ∀ i, r * x i = x i * p) (hry : ∀ i, r * y i = y i * p)
    {S : Subgroup (Q × Multiplicative (ZMod 2))}
    (hS : S = Subgroup.closure {(p, .ofAdd 1), (q, .ofAdd 1), (r, 1)})
    {z : Q × Multiplicative (ZMod 2)} (hz : z ∈ S) :
    ∃ z₀ ∈ S, ∃ z₁ ∈ S, z₀.2 * z₁.2 = z.2 ∧
      (z.2 = 1 → ∀ i, z.1 * x i = x i * z₀.1 ∧ z.1 * y i = y i * z₁.1) ∧
      (z.2 ≠ 1 → ∀ i, z.1 * x i = y i * z₀.1 ∧ z.1 * y i = x i * z₁.1) := by
  have hp : (p, Multiplicative.ofAdd (1 : ZMod 2)) ∈ S := by
    rw [hS]; exact Subgroup.subset_closure (by simp)
  have hq : (q, Multiplicative.ofAdd (1 : ZMod 2)) ∈ S := by
    rw [hS]; exact Subgroup.subset_closure (by simp)
  have hr : (r, (1 : Multiplicative (ZMod 2))) ∈ S := by
    rw [hS]; exact Subgroup.subset_closure (by simp)
  have h2 (e f : Multiplicative (ZMod 2)) (he : e ≠ 1) (hf : f ≠ 1) : e * f = 1 := by
    revert e f; decide
  have h1 (e : Multiplicative (ZMod 2)) : e⁻¹ = e := by revert e; decide
  have hz' : z ∈ Subgroup.closure
      {(p, Multiplicative.ofAdd (1 : ZMod 2)), (q, .ofAdd 1), (r, 1)} := hS ▸ hz
  clear hz
  induction hz' using Subgroup.closure_induction with
  | mem z hz =>
    rcases hz with rfl | rfl | rfl
    · exact ⟨_, hq, _, hr, by simp only []; decide,
        fun h => absurd h (by simp only []; decide), fun _ i => ⟨hpx i, hpy i⟩⟩
    · exact ⟨_, hr, _, hq, by simp only []; decide,
        fun h => absurd h (by simp only []; decide), fun _ i => ⟨hqx i, hqy i⟩⟩
    · exact ⟨_, hp, _, hp, by simp only []; decide, fun _ i => ⟨hrx i, hry i⟩,
        fun h => absurd rfl h⟩
  | one => exact ⟨1, S.one_mem, 1, S.one_mem, by simp, by simp, by simp⟩
  | mul z w _ _ ihz ihw =>
    obtain ⟨z₀, hz₀, z₁, hz₁, hz2, hze, hzo⟩ := ihz
    obtain ⟨w₀, hw₀, w₁, hw₁, hw2, hwe, hwo⟩ := ihw
    by_cases hw : w.2 = 1
    · refine ⟨z₀ * w₀, S.mul_mem hz₀ hw₀, z₁ * w₁, S.mul_mem hz₁ hw₁, ?_, ?_, ?_⟩
      · simp only [Prod.snd_mul, ← hz2, ← hw2]; exact mul_mul_mul_comm _ _ _ _
      · intro h i
        have hz : z.2 = 1 := by simpa [hw] using h
        simp only [Prod.fst_mul, mul_assoc, hwe hw i]
        simp only [← mul_assoc, hze hz i, and_self]
      · intro h i
        have hz : z.2 ≠ 1 := by simpa [hw] using h
        simp only [Prod.fst_mul, mul_assoc, hwe hw i]
        simp only [← mul_assoc, hzo hz i, and_self]
    · refine ⟨z₁ * w₀, S.mul_mem hz₁ hw₀, z₀ * w₁, S.mul_mem hz₀ hw₁, ?_, ?_, ?_⟩
      · simp only [Prod.snd_mul, ← hz2, ← hw2]
        rw [mul_mul_mul_comm, mul_comm z₁.2]
      · intro h i
        have hz : z.2 ≠ 1 := fun hz => hw (by simpa [hz] using h)
        simp only [Prod.fst_mul, mul_assoc, hwo hw i]
        simp only [← mul_assoc, hzo hz i, and_self]
      · intro h i
        have hz : z.2 = 1 := by_contra fun hz => h (h2 _ _ hz hw)
        simp only [Prod.fst_mul, mul_assoc, hwo hw i]
        simp only [← mul_assoc, hze hz i, and_self]
  | inv z _ ih =>
    obtain ⟨z₀, hz₀, z₁, hz₁, hz2, hze, hzo⟩ := ih
    have move {a b c : Q} (h : z.1 * a = b * c) : z.1⁻¹ * b = a * c⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, h, mul_inv_cancel_right]
    by_cases hz : z.2 = 1
    · refine ⟨z₀⁻¹, S.inv_mem hz₀, z₁⁻¹, S.inv_mem hz₁, ?_, ?_, ?_⟩
      · simp only [Prod.snd_inv, h1, hz2]
      · exact fun _ i => ⟨move (hze hz i).1, move (hze hz i).2⟩
      · exact fun h => absurd (by simp [hz]) h
    · refine ⟨z₁⁻¹, S.inv_mem hz₁, z₀⁻¹, S.inv_mem hz₀, ?_, ?_, ?_⟩
      · simp only [Prod.snd_inv, h1, ← hz2, mul_comm]
      · exact fun h => absurd (by simpa using h) hz
      · exact fun _ i => ⟨move (hzo hz i).2, move (hzo hz i).1⟩

/-- If an odd element has finite order, then `x i = y i * w` for a single element `w`. -/
private theorem exists_eq_mul_of_pow_eq_one {ι : Type*} [Nonempty ι] {x y : ι → Q} {p q r : Q}
    (hpx : ∀ i, p * x i = y i * q) (hpy : ∀ i, p * y i = x i * r)
    (hqx : ∀ i, q * x i = y i * r) (hqy : ∀ i, q * y i = x i * q)
    (hrx : ∀ i, r * x i = x i * p) (hry : ∀ i, r * y i = y i * p)
    {k : ℕ} (hk : 0 < k) (hp : p ^ k = 1) : ∃ w, ∀ i, x i = y i * w := by
  obtain ⟨S, hS⟩ : ∃ S : Subgroup (Q × Multiplicative (ZMod 2)),
      S = Subgroup.closure {(p, .ofAdd 1), (q, .ofAdd 1), (r, 1)} := ⟨_, rfl⟩
  suffices H : ∀ k : ℕ, 0 < k → ∀ g : Q, (g, Multiplicative.ofAdd (1 : ZMod 2)) ∈ S →
      g ^ k = 1 → ∃ w, ∀ i, x i = y i * w from
    H k hk p (by rw [hS]; exact Subgroup.subset_closure (by simp)) hp
  have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk g hg hgk
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · obtain ⟨z₀, hz₀, z₁, hz₁, h01, -, ho⟩ := exists_sections hpx hpy hqx hqy hrx hry hS hg
      have ho := ho hne
      obtain ⟨i⟩ := ‹Nonempty ι›
      have hmem : (z₁.1 * z₀.1, Multiplicative.ofAdd (1 : ZMod 2)) ∈ S := by
        have := S.mul_mem hz₁ hz₀
        rwa [Prod.mul_def, mul_comm z₁.2, h01] at this
      refine ih m (by omega) (by omega) _ hmem ?_
      have hsq : g ^ 2 * x i = x i * (z₁.1 * z₀.1) := by
        have h := ho i
        simp only at h
        rw [pow_two, mul_assoc, h.1, ← mul_assoc, h.2, mul_assoc]
      have hconj : z₁.1 * z₀.1 = (x i)⁻¹ * g ^ 2 * ((x i)⁻¹)⁻¹ := by
        rw [inv_inv, mul_assoc, hsq, inv_mul_cancel_left]
      rw [hconj, conj_pow, ← pow_mul, hgk, mul_one, mul_inv_cancel]
    · have hodd : (g ^ (2 * m + 1), Multiplicative.ofAdd (1 : ZMod 2)) ∈ S := by
        have h := S.pow_mem hg (2 * m + 1)
        have h2 : Multiplicative.ofAdd (1 : ZMod 2) ^ 2 = 1 := by decide
        rwa [Prod.pow_mk, pow_succ (Multiplicative.ofAdd (1 : ZMod 2)), pow_mul, h2, one_pow,
          one_mul] at h
      obtain ⟨z₀, -, z₁, -, -, -, ho⟩ := exists_sections hpx hpy hqx hqy hrx hry hS hodd
      refine ⟨z₀.1, fun i => ?_⟩
      have h := (ho hne i).1
      simpa only [hgk, one_mul] using h

end Collapse

/-! ### The real tree spanned by a zero-hyperbolic space -/

section Hull

variable {V : Type*} [PseudoMetricSpace V]

/-- The four-point condition of a zero-hyperbolic space, in terms of distances. -/
private theorem four_point (hV : Metric.IsDeltaHyperbolic V 0) (x y z w : V) :
    dist x z + dist y w ≤ max (dist x y + dist z w) (dist y z + dist x w) := by
  have h := hV.four_point w x y z
  simp only [Metric.gromovProduct_eq, sub_zero, min_le_iff] at h
  rw [le_max_iff]
  have h1 := dist_comm w x
  have h2 := dist_comm w y
  have h3 := dist_comm w z
  rcases h with h | h
  · left; linarith
  · right; linarith

variable (V) in
/-- A point of a segment joining two points of `V`: the ends `pt false` and `pt true` of the
segment, and the distances `wt false` and `wt true` of the point to these ends. -/
private structure SegPt where
  /-- The two ends of the segment. -/
  pt : Bool → V
  /-- The distances to the two ends. -/
  wt : Bool → ℝ
  wt_nonneg : ∀ i, 0 ≤ wt i
  wt_add : wt false + wt true = dist (pt false) (pt true)

namespace SegPt

/-- The distance of two points of segments of a zero-hyperbolic space: the largest of the four
numbers `dist a b - α - β`, for `a` an end of the first segment at distance `α` from the first
point, and `b` an end of the second segment at distance `β` from the second point. -/
private noncomputable def gap (p q : SegPt V) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun ij : Bool × Bool =>
    dist (p.pt ij.1) (q.pt ij.2) - p.wt ij.1 - q.wt ij.2

private theorem le_gap (p q : SegPt V) (i j : Bool) :
    dist (p.pt i) (q.pt j) - p.wt i - q.wt j ≤ p.gap q :=
  Finset.le_sup' (fun ij : Bool × Bool => dist (p.pt ij.1) (q.pt ij.2) - p.wt ij.1 - q.wt ij.2)
    (Finset.mem_univ (i, j))

private theorem exists_gap_eq (p q : SegPt V) :
    ∃ i j, p.gap q = dist (p.pt i) (q.pt j) - p.wt i - q.wt j := by
  obtain ⟨ij, -, h⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Bool × Bool))
    fun ij => dist (p.pt ij.1) (q.pt ij.2) - p.wt ij.1 - q.wt ij.2
  exact ⟨ij.1, ij.2, h⟩

private theorem wt_add_not (p : SegPt V) (i : Bool) :
    p.wt i + p.wt (!i) = dist (p.pt i) (p.pt !i) := by
  cases i
  · exact p.wt_add
  · rw [add_comm, dist_comm]; exact p.wt_add

private theorem gap_self (p : SegPt V) : p.gap p = 0 := by
  apply le_antisymm
  · obtain ⟨i, j, h⟩ := p.exists_gap_eq p
    rw [h]
    by_cases hij : i = j
    · subst hij
      rw [dist_self]
      linarith [p.wt_nonneg i]
    · obtain rfl : j = !i := by cases i <;> cases j <;> simp_all
      linarith [p.wt_add_not i]
  · linarith [p.le_gap p false true, p.wt_add]

private theorem gap_comm (p q : SegPt V) : p.gap q = q.gap p := by
  apply le_antisymm
  · obtain ⟨i, j, h⟩ := p.exists_gap_eq q
    rw [h, dist_comm]
    linarith [q.le_gap p j i]
  · obtain ⟨i, j, h⟩ := q.exists_gap_eq p
    rw [h, dist_comm]
    linarith [p.le_gap q j i]

private theorem gap_triangle (hV : Metric.IsDeltaHyperbolic V 0) (p q r : SegPt V) :
    p.gap r ≤ p.gap q + q.gap r := by
  obtain ⟨i, j, h⟩ := p.exists_gap_eq r
  rw [h]
  rcases le_max_iff.1 (four_point hV (p.pt i) (q.pt false) (r.pt j) (q.pt true)) with h | h
  · linarith [p.le_gap q i false, q.le_gap r true j, q.wt_add, dist_comm (r.pt j) (q.pt true)]
  · linarith [p.le_gap q i true, q.le_gap r false j, q.wt_add]

private theorem gap_four_point (hV : Metric.IsDeltaHyperbolic V 0) (p q r s : SegPt V) :
    p.gap r + q.gap s ≤ max (p.gap q + r.gap s) (q.gap r + p.gap s) := by
  obtain ⟨i, k, h⟩ := p.exists_gap_eq r
  obtain ⟨j, l, h'⟩ := q.exists_gap_eq s
  rw [h, h', le_max_iff]
  rcases le_max_iff.1 (four_point hV (p.pt i) (q.pt j) (r.pt k) (s.pt l)) with h | h
  · left; linarith [p.le_gap q i j, r.le_gap s k l]
  · right; linarith [q.le_gap r j k, p.le_gap s i l]

/-- The point of the segment from `u` to `v` at distance `t` from `u`. -/
private def mk' (u v : V) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ dist u v) : SegPt V where
  pt i := bif i then v else u
  wt i := bif i then dist u v - t else t
  wt_nonneg i := by cases i <;> simp [h0, h1]
  wt_add := by simp

private theorem mk'_pt (u v : V) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ dist u v) (i : Bool) :
    (mk' u v t h0 h1).pt i = bif i then v else u := rfl

private theorem mk'_wt (u v : V) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ dist u v) (i : Bool) :
    (mk' u v t h0 h1).wt i = bif i then dist u v - t else t := rfl

/-- A point of `V`, as a point of a segment of length zero. -/
private def const (v : V) : SegPt V := mk' v v 0 le_rfl dist_nonneg

private theorem gap_mk' (u v : V) {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ dist u v) (ht0 : 0 ≤ t)
    (ht1 : t ≤ dist u v) : (mk' u v s hs0 hs1).gap (mk' u v t ht0 ht1) = |s - t| := by
  apply le_antisymm
  · obtain ⟨i, j, h⟩ := (mk' u v s hs0 hs1).exists_gap_eq (mk' u v t ht0 ht1)
    rw [h]
    have := abs_nonneg (s - t)
    have := le_abs_self (s - t)
    have := neg_abs_le (s - t)
    cases i <;> cases j <;>
      simp only [mk'_pt, mk'_wt, Bool.cond_true, Bool.cond_false, dist_self, dist_comm v u] <;>
      linarith
  · rw [abs_le']
    have h1 := (mk' u v s hs0 hs1).le_gap (mk' u v t ht0 ht1) false true
    have h2 := (mk' u v s hs0 hs1).le_gap (mk' u v t ht0 ht1) true false
    simp only [mk'_pt, mk'_wt, Bool.cond_true, Bool.cond_false, dist_comm v u] at h1 h2
    exact ⟨by linarith, by linarith⟩

private theorem gap_const (p : SegPt V) (v : V) (i : Bool) :
    p.gap (const v) ≤ p.wt i + dist (p.pt i) v := by
  obtain ⟨j, k, h⟩ := p.exists_gap_eq (const v)
  have hk : (const v).pt k = v := by cases k <;> rfl
  have hk' : (const v).wt k = 0 := by cases k <;> simp [const, mk'_wt]
  rw [h, hk, hk']
  by_cases hij : j = i
  · subst hij
    linarith [p.wt_nonneg j]
  · obtain rfl : j = !i := by cases i <;> cases j <;> simp_all
    linarith [p.wt_add_not i, dist_triangle (p.pt !i) (p.pt i) v, dist_comm (p.pt i) (p.pt !i)]

private theorem gap_const_const (u v : V) : (const u).gap (const v) = dist u v := by
  apply le_antisymm
  · simpa [const, mk'_wt, mk'_pt] using (const u).gap_const v false
  · simpa [const, mk'_wt, mk'_pt] using (const u).le_gap (const v) false false

/-- A point of a segment is determined by upper bounds for the distances to the ends. -/
private theorem gap_mk'_le_zero (hV : Metric.IsDeltaHyperbolic V 0) (p : SegPt V) (u v : V) {t : ℝ}
    (h0 : 0 ≤ t) (h1 : t ≤ dist u v) (hu : p.gap (const u) ≤ t)
    (hv : p.gap (const v) ≤ dist u v - t) : p.gap (mk' u v t h0 h1) ≤ 0 := by
  have h := gap_four_point hV p (const u) (mk' u v t h0 h1) (const v)
  have hzu := (mk' u v t h0 h1).gap_const u false
  have hzv := (mk' u v t h0 h1).gap_const v true
  simp only [mk'_pt, mk'_wt, Bool.cond_true, Bool.cond_false, dist_self, add_zero] at hzu hzv
  rw [gap_const_const, gap_comm (const u)] at h
  rcases le_max_iff.1 h with h | h <;> linarith

end SegPt

end Hull

section Tree

variable {V : Type*} [PseudoMetricSpace V] [hV : Fact (Metric.IsDeltaHyperbolic V 0)]

private noncomputable instance instPseudoMetricSpaceSegPt : PseudoMetricSpace (SegPt V) where
  dist := SegPt.gap
  dist_self := SegPt.gap_self
  dist_comm := SegPt.gap_comm
  dist_triangle := SegPt.gap_triangle hV.out

/-- Isometries of `V` act on segments by moving their ends. -/
private instance instMulActionSegPt : MulAction (V ≃ᵢ V) (SegPt V) where
  smul g p := ⟨fun i => g (p.pt i), p.wt, p.wt_nonneg, by rw [g.dist_eq]; exact p.wt_add⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private instance instIsIsometricSMulSegPt : IsIsometricSMul (V ≃ᵢ V) (SegPt V) :=
  ⟨fun g => Isometry.of_dist_eq fun p q => by
    change Finset.univ.sup' Finset.univ_nonempty (fun ij : Bool × Bool =>
      dist (g (p.pt ij.1)) (g (q.pt ij.2)) - p.wt ij.1 - q.wt ij.2) = p.gap q
    simp only [g.dist_eq]
    rfl⟩

variable (V) in
/-- The real tree spanned by a zero-hyperbolic space `V`: the points of segments joining points
of `V`, two of them being identified when their distance is zero. -/
private abbrev Tree : Type _ := SeparationQuotient (SegPt V)

/-- The class of a point of a segment. -/
private noncomputable def Tree.mk (p : SegPt V) : Tree V := SeparationQuotient.mk p

/-- The canonical map from `V` to its tree. -/
private noncomputable def Tree.vertex (v : V) : Tree V := Tree.mk (.const v)

private theorem Tree.exists_rep (x : Tree V) : ∃ p, Tree.mk p = x :=
  SeparationQuotient.surjective_mk x

private theorem Tree.dist_mk (p q : SegPt V) : dist (Tree.mk p) (Tree.mk q) = p.gap q :=
  SeparationQuotient.dist_mk p q

private theorem Tree.dist_vertex (u v : V) :
    dist (Tree.vertex u) (Tree.vertex v) = dist u v :=
  (Tree.dist_mk _ _).trans (SegPt.gap_const_const u v)

private theorem Tree.mk_eq_of_gap_le {p q : SegPt V} (h : p.gap q ≤ 0) :
    Tree.mk p = Tree.mk q :=
  dist_le_zero.1 ((Tree.dist_mk p q).trans_le h)

private instance instIsIsometricSMulTree : IsIsometricSMul (V ≃ᵢ V) (Tree V) :=
  ⟨fun g => Isometry.of_dist_eq fun x y => by
    obtain ⟨p, rfl⟩ := x.exists_rep
    obtain ⟨q, rfl⟩ := y.exists_rep
    exact (Tree.dist_mk (g • p) (g • q)).trans
      ((dist_smul g p q).trans (Tree.dist_mk p q).symm)⟩

private theorem Tree.smul_vertex (g : V ≃ᵢ V) (v : V) :
    g • Tree.vertex v = Tree.vertex (g v) := by
  change Tree.mk (g • SegPt.const v) = _
  apply Tree.mk_eq_of_gap_le
  refine (SegPt.gap_const _ _ false).trans ?_
  change (SegPt.const v).wt false + dist (g ((SegPt.const v).pt false)) (g v) ≤ 0
  simp [SegPt.const, SegPt.mk'_wt, SegPt.mk'_pt]

/-- The tree of a zero-hyperbolic space is geodesic. -/
private theorem Tree.isGeodesicSpace : IsGeodesicSpace (Tree V) := by
  intro x y
  obtain ⟨p, rfl⟩ := x.exists_rep
  obtain ⟨q, rfl⟩ := y.exists_rep
  obtain ⟨i, j, h⟩ := p.exists_gap_eq q
  have hp := p.wt_nonneg i
  have hq := q.wt_nonneg j
  have hD : 0 ≤ p.gap q := (Tree.dist_mk p q) ▸ dist_nonneg
  have hpi : p.gap (.const (p.pt i)) ≤ p.wt i := by simpa using p.gap_const (p.pt i) i
  have hqj : q.gap (.const (q.pt j)) ≤ q.wt j := by simpa using q.gap_const (q.pt j) j
  have mem (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ p.gap q) :
      0 ≤ p.wt i + t ∧ p.wt i + t ≤ dist (p.pt i) (q.pt j) := ⟨by linarith, by linarith⟩
  rw [Tree.dist_mk]
  refine ⟨fun t => if ht : 0 ≤ p.wt i + t ∧ p.wt i + t ≤ dist (p.pt i) (q.pt j) then
    Tree.mk (.mk' (p.pt i) (q.pt j) (p.wt i + t) ht.1 ht.2) else Tree.mk p, ?_, ?_, ?_⟩
  · beta_reduce
    rw [dite_eq_left (mem 0 le_rfl hD)]
    refine (Tree.mk_eq_of_gap_le (SegPt.gap_mk'_le_zero hV.out p _ _ _ _ ?_ ?_)).symm
    · linarith
    · linarith [SegPt.gap_triangle hV.out p q (.const (q.pt j))]
  · beta_reduce
    rw [dite_eq_left (mem _ hD le_rfl)]
    refine (Tree.mk_eq_of_gap_le (SegPt.gap_mk'_le_zero hV.out q _ _ _ _ ?_ ?_)).symm
    · linarith [SegPt.gap_triangle hV.out q p (.const (p.pt i)), p.gap_comm q]
    · linarith
  · intro s hs t ht
    beta_reduce
    rw [dite_eq_left (mem s hs.1 hs.2), dite_eq_left (mem t ht.1 ht.2), Tree.dist_mk, SegPt.gap_mk',
      add_sub_add_left_eq_sub]

/-- The four-point condition of a zero-hyperbolic metric space implies the CAT(0) one. -/
private theorem Tree.isCAT0FourPoint : IsCAT0FourPoint (Tree V) := by
  intro x y z w
  have h : dist x z + dist y w ≤ max (dist x y + dist z w) (dist y z + dist x w) := by
    obtain ⟨p, rfl⟩ := x.exists_rep
    obtain ⟨q, rfl⟩ := y.exists_rep
    obtain ⟨r, rfl⟩ := z.exists_rep
    obtain ⟨s, rfl⟩ := w.exists_rep
    simpa only [Tree.dist_mk] using SegPt.gap_four_point hV.out p q r s
  have h1 := dist_triangle4 x y w z
  have h2 := dist_triangle4 x w y z
  have h3 := dist_triangle4 y x z w
  have h4 := dist_triangle4 y z x w
  rw [dist_comm w z] at h1
  rw [dist_comm w y] at h2
  rw [dist_comm y x] at h3
  rw [dist_comm z x] at h4
  rw [dist_comm w x]
  have n1 : 0 ≤ dist x z + dist y w := by positivity
  have n2 : 0 ≤ dist x z := dist_nonneg
  have n3 : 0 ≤ dist y w := dist_nonneg
  rcases le_max_iff.1 h with h | h
  · have a := pow_le_pow_left₀ n1 h 2
    have b : (dist x z - dist y w) ^ 2 ≤ (dist y z + dist x w) ^ 2 :=
      sq_le_sq' (by linarith) (by linarith)
    nlinarith [sq_nonneg (dist x y - dist z w), sq_nonneg (dist y z - dist x w)]
  · have a := pow_le_pow_left₀ n1 h 2
    have b : (dist x z - dist y w) ^ 2 ≤ (dist x y + dist z w) ^ 2 :=
      sq_le_sq' (by linarith) (by linarith)
    nlinarith [sq_nonneg (dist x y - dist z w), sq_nonneg (dist y z - dist x w)]

/-- The segments of `V` subdivide into segments of length at most one. -/
private def HasUnitSteps (V : Type*) [PseudoMetricSpace V] : Prop :=
  ∀ u v : V, ∀ t, 0 ≤ t → t ≤ dist u v → ∃ w w' : V, ∃ s, 0 ≤ s ∧ s ≤ dist w w' ∧
    dist w w' ≤ 1 ∧ s + dist w u ≤ t ∧ dist w w' - s + dist w' v ≤ dist u v - t

private theorem Tree.exists_unit_segment (hstep : HasUnitSteps V) (x : Tree V) :
    ∃ (w w' : V) (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ dist w w'),
      dist w w' ≤ 1 ∧ x = Tree.mk (.mk' w w' s h0 h1) := by
  obtain ⟨p, rfl⟩ := x.exists_rep
  have ht : p.wt false ≤ dist (p.pt false) (p.pt true) := by
    linarith [p.wt_add, p.wt_nonneg true]
  obtain ⟨w, w', s, h0, h1, h2, h3, h4⟩ :=
    hstep (p.pt false) (p.pt true) (p.wt false) (p.wt_nonneg _) ht
  refine ⟨w, w', s, h0, h1, h2, ?_⟩
  trans Tree.mk (.mk' (p.pt false) (p.pt true) (p.wt false) (p.wt_nonneg _) ht)
  · refine Tree.mk_eq_of_gap_le (SegPt.gap_mk'_le_zero hV.out p _ _ _ _ ?_ ?_)
    · simpa using p.gap_const (p.pt false) false
    · have := p.gap_const (p.pt true) true
      rw [dist_self] at this
      linarith [p.wt_add]
  · refine (Tree.mk_eq_of_gap_le (SegPt.gap_mk'_le_zero hV.out _ _ _ _ _ ?_ ?_)).symm
    · exact (SegPt.gap_const _ _ false).trans h3
    · exact (SegPt.gap_const _ _ true).trans h4

private theorem Tree.exists_vertex_near (hstep : HasUnitSteps V) (x : Tree V) :
    ∃ v : V, dist x (Tree.vertex v) ≤ 1 := by
  obtain ⟨w, w', s, h0, h1, h2, rfl⟩ := x.exists_unit_segment hstep
  refine ⟨w, ?_⟩
  have h := (SegPt.mk' w w' s h0 h1).gap_const w false
  simp only [SegPt.mk'_pt, SegPt.mk'_wt, Bool.cond_false, dist_self, add_zero] at h
  exact (Tree.dist_mk _ _).trans_le (h.trans (h1.trans h2))

/-- The tree of a zero-hyperbolic space with finite balls and unit steps is proper. -/
private theorem Tree.properSpace (hstep : HasUnitSteps V)
    (hball : ∀ (v : V) (r : ℝ), {w | dist w v ≤ r}.Finite) : ProperSpace (Tree V) := by
  refine ⟨fun x r => ?_⟩
  obtain ⟨p, rfl⟩ := x.exists_rep
  let F : Set V := {w | dist w (p.pt false) ≤ 1 + r + p.wt false}
  let seg (w w' : V) : Set.Icc 0 (dist w w') → Tree V :=
    fun s => Tree.mk (.mk' w w' s s.2.1 s.2.2)
  have hseg (w w' : V) : IsCompact (Set.range (seg w w')) := by
    have : Isometry (seg w w') := Isometry.of_dist_eq fun s t => by
      rw [Tree.dist_mk, SegPt.gap_mk', Subtype.dist_eq, Real.dist_eq]
    exact isCompact_range this.continuous
  have hF : F.Finite := hball _ _
  have hK : IsCompact (⋃ w ∈ F, ⋃ w' ∈ F, Set.range (seg w w')) :=
    hF.isCompact_biUnion fun w _ => hF.isCompact_biUnion fun w' _ => hseg w w'
  refine hK.of_isClosed_subset Metric.isClosed_closedBall fun y hy => ?_
  obtain ⟨w, w', s, h0, h1, h2, rfl⟩ := y.exists_unit_segment hstep
  rw [Metric.mem_closedBall, Tree.dist_mk] at hy
  have hp := p.gap_const (p.pt false) false
  rw [dist_self, add_zero] at hp
  have near (v : V) (hv : (SegPt.mk' w w' s h0 h1).gap (.const v) ≤ 1) : v ∈ F := by
    have a := SegPt.gap_triangle hV.out (.const v) (.mk' w w' s h0 h1) (.const (p.pt false))
    have b := SegPt.gap_triangle hV.out (.mk' w w' s h0 h1) p (.const (p.pt false))
    rw [SegPt.gap_const_const, SegPt.gap_comm] at a
    change dist v (p.pt false) ≤ _
    linarith
  have hw := (SegPt.mk' w w' s h0 h1).gap_const w false
  have hw' := (SegPt.mk' w w' s h0 h1).gap_const w' true
  simp only [SegPt.mk'_pt, SegPt.mk'_wt, Bool.cond_false, Bool.cond_true, dist_self,
    add_zero] at hw hw'
  simp only [Set.mem_iUnion]
  exact ⟨w, near w (by linarith), w', near w' (by linarith), ⟨s, h0, h1⟩, rfl⟩

end Tree

/-! ### Products and geometric actions -/

section Product

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

private theorem prod_dist_sq (x y : WithLp 2 (X × Y)) :
    dist x y ^ 2 = dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2 := by
  have h : 0 ≤ dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2 := by positivity
  rw [WithLp.prod_dist_eq_add (by norm_num) x y]
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, ← Real.sqrt_eq_rpow, Real.sq_sqrt h]

private theorem dist_fst_le (x y : WithLp 2 (X × Y)) : dist x.fst y.fst ≤ dist x y := by
  refine abs_le_of_sq_le_sq' ?_ dist_nonneg |>.2
  rw [prod_dist_sq]
  linarith [sq_nonneg (dist x.snd y.snd)]

private theorem dist_snd_le (x y : WithLp 2 (X × Y)) : dist x.snd y.snd ≤ dist x y := by
  refine abs_le_of_sq_le_sq' ?_ dist_nonneg |>.2
  rw [prod_dist_sq]
  linarith [sq_nonneg (dist x.fst y.fst)]

private theorem prod_dist_le (x y : WithLp 2 (X × Y)) :
    dist x y ≤ dist x.fst y.fst + dist x.snd y.snd := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [prod_dist_sq]
  nlinarith [mul_nonneg (dist_nonneg (x := x.fst) (y := y.fst))
    (dist_nonneg (x := x.snd) (y := y.snd))]

/-- The Euclidean product of two CAT(0) spaces is CAT(0). -/
private theorem isCATZero_prod (hX : IsCATZero X) (hY : IsCATZero Y) :
    IsCATZero (WithLp 2 (X × Y)) := by
  obtain ⟨⟨x₀⟩, gX, fX⟩ := hX
  obtain ⟨⟨y₀⟩, gY, fY⟩ := hY
  refine ⟨⟨WithLp.toLp 2 (x₀, y₀)⟩, fun x y => ?_, fun x y z w => ?_⟩
  · obtain ⟨γ, hγ0, hγ1, hγ⟩ := gX x.fst y.fst
    obtain ⟨δ, hδ0, hδ1, hδ⟩ := gY x.snd y.snd
    rcases eq_or_ne (dist x y) 0 with h0 | h0
    · rw [h0]
      refine ⟨fun _ => x, rfl, dist_eq_zero.1 h0, fun s hs t ht => ?_⟩
      obtain rfl : s = 0 := le_antisymm hs.2 hs.1
      obtain rfl : t = 0 := le_antisymm ht.2 ht.1
      simp
    have hL : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
    have mem {c t : ℝ} (hc : 0 ≤ c) (ht : t ∈ Set.Icc 0 (dist x y)) :
        t / dist x y * c ∈ Set.Icc 0 c := by
      have h1 : t / dist x y ≤ 1 := (div_le_one hL).2 ht.2
      have h2 : 0 ≤ t / dist x y := div_nonneg ht.1 hL.le
      exact ⟨mul_nonneg h2 hc, mul_le_of_le_one_left hc h1⟩
    refine ⟨fun t => WithLp.toLp 2 (γ (t / dist x y * dist x.fst y.fst),
      δ (t / dist x y * dist x.snd y.snd)), ?_, ?_, fun s hs t ht => ?_⟩
    · simp only [zero_div, zero_mul, hγ0, hδ0]
      rfl
    · simp only [div_self h0, one_mul, hγ1, hδ1]
      rfl
    · refine (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).1 ?_
      rw [prod_dist_sq]
      change dist (γ _) (γ _) ^ 2 + dist (δ _) (δ _) ^ 2 = _
      rw [hγ _ (mem dist_nonneg hs) _ (mem dist_nonneg ht),
        hδ _ (mem dist_nonneg hs) _ (mem dist_nonneg ht), sq_abs, sq_abs, sq_abs]
      have h := prod_dist_sq x y
      field_simp
      rw [h]
      ring
  · simp only [prod_dist_sq]
    linarith [fX x.fst y.fst z.fst w.fst, fY x.snd y.snd z.snd w.snd]

private theorem properSpace_prod [ProperSpace X] [ProperSpace Y] :
    ProperSpace (WithLp 2 (X × Y)) := by
  refine ⟨fun x r => ?_⟩
  have hK := ((isCompact_closedBall x.fst r).prod (isCompact_closedBall x.snd r)).image
    (WithLp.prod_continuous_toLp 2 X Y)
  refine hK.of_isClosed_subset Metric.isClosed_closedBall fun y hy =>
    ⟨(y.fst, y.snd), ⟨?_, ?_⟩, rfl⟩
  · exact (dist_fst_le y x).trans hy
  · exact (dist_snd_le y x).trans hy

end Product

/-- **Geometric actions on products of two trees.** Let `G` act by isometries on two
zero-hyperbolic spaces `V` and `W` with finite balls and unit steps. If only finitely many elements
move the base point `(v₀, w₀)` by a bounded amount, and the orbit of the base point is coarsely
dense in `V × W`, then `G` acts geometrically on the Euclidean product of the trees of `V` and
`W`, a proper CAT(0) space. -/
private theorem exists_geometric_action {G V W : Type} [Group G] [PseudoMetricSpace V]
    [PseudoMetricSpace W] (hV : Metric.IsDeltaHyperbolic V 0) (hW : Metric.IsDeltaHyperbolic W 0)
    (sV : HasUnitSteps V) (sW : HasUnitSteps W)
    (bV : ∀ (v : V) (r : ℝ), {w | dist w v ≤ r}.Finite)
    (bW : ∀ (v : W) (r : ℝ), {w | dist w v ≤ r}.Finite)
    (φ : G →* V ≃ᵢ V) (ψ : G →* W ≃ᵢ W) (v₀ : V) (w₀ : W)
    (hfin : ∀ r : ℝ, {g | dist (φ g v₀) v₀ ≤ r ∧ dist (ψ g w₀) w₀ ≤ r}.Finite) {R : ℝ}
    (hR : ∀ v w, ∃ g, dist (φ g v₀) v ≤ R ∧ dist (ψ g w₀) w ≤ R) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : ProperSpace X) (_ : MulAction G X),
      IsCATZero X ∧ IsIsometricSMul G X ∧ ProperlyDiscontinuousSMul G X ∧
        ∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ g : G, x ∈ (fun y => g • y) '' K := by
  have : Fact (Metric.IsDeltaHyperbolic V 0) := ⟨hV⟩
  have : Fact (Metric.IsDeltaHyperbolic W 0) := ⟨hW⟩
  have : ProperSpace (Tree V) := Tree.properSpace sV bV
  have : ProperSpace (Tree W) := Tree.properSpace sW bW
  have hproper : ProperSpace (WithLp 2 (Tree V × Tree W)) := properSpace_prod
  let act : MulAction G (WithLp 2 (Tree V × Tree W)) :=
    { smul := fun g z => WithLp.toLp 2 (φ g • z.fst, ψ g • z.snd)
      one_smul := fun z => by
        change WithLp.toLp 2 (φ 1 • z.fst, ψ 1 • z.snd) = z
        rw [map_one, map_one, one_smul, one_smul]
        rfl
      mul_smul := fun g h z => by
        change WithLp.toLp 2 (φ (g * h) • z.fst, ψ (g * h) • z.snd) =
          WithLp.toLp 2 (φ g • φ h • z.fst, ψ g • ψ h • z.snd)
        rw [map_mul, map_mul, mul_smul, mul_smul] }
  have hdist (g : G) (x y : WithLp 2 (Tree V × Tree W)) : dist (g • x) (g • y) = dist x y := by
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
    rw [prod_dist_sq, prod_dist_sq]
    change dist (φ g • x.fst) (φ g • y.fst) ^ 2 + dist (ψ g • x.snd) (ψ g • y.snd) ^ 2 = _
    rw [dist_smul, dist_smul]
  let o : WithLp 2 (Tree V × Tree W) := WithLp.toLp 2 (Tree.vertex v₀, Tree.vertex w₀)
  refine ⟨WithLp 2 (Tree V × Tree W), inferInstance, hproper, act,
    isCATZero_prod ⟨⟨Tree.vertex v₀⟩, Tree.isGeodesicSpace, Tree.isCAT0FourPoint⟩
      ⟨⟨Tree.vertex w₀⟩, Tree.isGeodesicSpace, Tree.isCAT0FourPoint⟩,
    ⟨fun g => Isometry.of_dist_eq (hdist g)⟩, ⟨fun {K L} hK hL => ?_⟩, ?_⟩
  · obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall o
    obtain ⟨r', hr'⟩ := hL.isBounded.subset_closedBall o
    refine (hfin (r + r')).subset ?_
    rintro g ⟨_, ⟨k, hk, rfl⟩, hl⟩
    have h1 : dist o k ≤ r := by rw [dist_comm]; exact hr hk
    have h2 : dist (g • k) o ≤ r' := hr' hl
    have h3 : dist (g • o) o ≤ r + r' :=
      (dist_triangle _ (g • k) _).trans (add_le_add ((hdist g o k).trans_le h1) h2)
    constructor
    · have h := (dist_fst_le (g • o) o).trans h3
      change dist (φ g • Tree.vertex v₀) (Tree.vertex v₀) ≤ _ at h
      rwa [Tree.smul_vertex, Tree.dist_vertex] at h
    · have h := (dist_snd_le (g • o) o).trans h3
      change dist (ψ g • Tree.vertex w₀) (Tree.vertex w₀) ≤ _ at h
      rwa [Tree.smul_vertex, Tree.dist_vertex] at h
  · refine ⟨Metric.closedBall o ((1 + R) + (1 + R)), isCompact_closedBall _ _, fun x => ?_⟩
    obtain ⟨v, hv⟩ := Tree.exists_vertex_near sV x.fst
    obtain ⟨w, hw⟩ := Tree.exists_vertex_near sW x.snd
    obtain ⟨g, hg1, hg2⟩ := hR v w
    refine ⟨g, g⁻¹ • x, ?_, smul_inv_smul g x⟩
    rw [Metric.mem_closedBall, ← hdist g, smul_inv_smul]
    refine (prod_dist_le _ _).trans (add_le_add ?_ ?_)
    · change dist x.fst (φ g • Tree.vertex v₀) ≤ _
      rw [Tree.smul_vertex]
      refine (dist_triangle _ (Tree.vertex v) _).trans (add_le_add hv ?_)
      rwa [Tree.dist_vertex, dist_comm]
    · change dist x.snd (ψ g • Tree.vertex w₀) ≤ _
      rw [Tree.smul_vertex]
      refine (dist_triangle _ (Tree.vertex w) _).trans (add_le_add hw ?_)
      rwa [Tree.dist_vertex, dist_comm]

/-! ### Free groups with the word metric -/

section FreeGroup

open FreeGroup

variable {n : ℕ}

private noncomputable instance instPseudoMetricSpaceFree (n : ℕ) :
    PseudoMetricSpace (FreeGroup (Fin n)) :=
  (⟨FreeGroup.of, FreeGroup.closure_range_of (Fin n)⟩ :
    Group.Generators (FreeGroup (Fin n)) (Fin n)).normedGroup.toPseudoMetricSpace

private theorem exists_length_eq_dist (u v : FreeGroup (Fin n)) :
    ∃ L : List (Fin n × Bool), (L.length : ℝ) = dist u v ∧ v = u * mk L := by
  obtain ⟨P, hP⟩ : ∃ P : Group.Generators (FreeGroup (Fin n)) (Fin n),
      P = ⟨FreeGroup.of, FreeGroup.closure_range_of (Fin n)⟩ := ⟨_, rfl⟩
  obtain ⟨L, hL, h⟩ := P.exists_isGeodesic (u⁻¹ * v)
  have hmk : P.wordProd L = mk L := by subst hP; exact lift_of_apply _
  refine ⟨L, ?_, by rw [← hmk, h, mul_inv_cancel_left]⟩
  rw [← hL.eq, h]
  subst hP
  exact (@dist_eq_norm_inv_mul _ (Group.Generators.normedGroup _).toSeminormedGroup u v).symm

private theorem dist_mul_mk_le (u : FreeGroup (Fin n)) (L : List (Fin n × Bool)) :
    dist u (u * mk L) ≤ L.length := by
  let P : Group.Generators (FreeGroup (Fin n)) (Fin n) :=
    ⟨FreeGroup.of, FreeGroup.closure_range_of (Fin n)⟩
  have hmk : P.wordProd L = mk L := lift_of_apply _
  have h : dist u (u * mk L) = (P.wordLength (u⁻¹ * (u * mk L)) : ℝ) :=
    @dist_eq_norm_inv_mul _ (Group.Generators.normedGroup _).toSeminormedGroup u _
  rw [h, inv_mul_cancel_left, ← hmk]
  exact_mod_cast P.wordLength_wordProd_le L

private theorem finite_ball_free (v : FreeGroup (Fin n)) (r : ℝ) :
    {w | dist w v ≤ r}.Finite := by
  refine ((List.finite_length_le (Fin n × Bool) ⌊r⌋₊).image fun L => v * mk L).subset ?_
  intro w hw
  obtain ⟨L, hL, rfl⟩ := exists_length_eq_dist v w
  refine ⟨L, Nat.le_floor ?_, rfl⟩
  rw [hL, dist_comm]
  exact hw

private theorem hasUnitSteps_free : HasUnitSteps (FreeGroup (Fin n)) := by
  intro u v t h0 h1
  obtain ⟨L, hL, rfl⟩ := exists_length_eq_dist u v
  rw [← hL] at h1 ⊢
  have hk := Nat.floor_le h0
  have hk' := Nat.lt_floor_add_one t
  have hkL : ⌊t⌋₊ ≤ L.length := Nat.floor_le_of_le h1
  set k := ⌊t⌋₊
  have hu : dist (u * mk (L.take k)) u ≤ k := by
    rw [dist_comm]
    refine (dist_mul_mk_le u _).trans ?_
    rw [List.length_take, min_eq_left hkL]
  rcases hkL.lt_or_eq with hlt | heq
  · have hw : dist (u * mk (L.take k)) (u * mk (L.take (k + 1))) ≤ 1 := by
      have h := dist_mul_mk_le (u * mk (L.take k)) [L[k]]
      rw [mul_assoc, mul_mk, List.take_concat_get'] at h
      simpa using h
    have hv : dist (u * mk (L.take (k + 1))) (u * mk L) ≤ L.length - (k + 1) := by
      have h := dist_mul_mk_le (u * mk (L.take (k + 1))) (L.drop (k + 1))
      rw [mul_assoc, mul_mk, List.take_append_drop, List.length_drop, Nat.cast_sub hlt] at h
      exact_mod_cast h
    have hd := dist_nonneg (x := u * mk (L.take k)) (y := u * mk (L.take (k + 1)))
    refine ⟨_, _, min (t - k) (dist (u * mk (L.take k)) (u * mk (L.take (k + 1)))),
      le_min (by linarith) hd, min_le_right _ _, hw, ?_, ?_⟩
    · linarith [min_le_left (t - k) (dist (u * mk (L.take k)) (u * mk (L.take (k + 1))))]
    · rcases min_choice (t - k) (dist (u * mk (L.take k)) (u * mk (L.take (k + 1)))) with h | h <;>
        rw [h] <;> linarith
  · have ht : t = L.length := le_antisymm h1 (heq ▸ hk)
    rw [heq, List.take_length] at hu
    refine ⟨u * mk L, u * mk L, 0, le_rfl, dist_nonneg, ?_, ?_, ?_⟩
    · simp
    · rw [zero_add, ht]; exact hu
    · simp [ht]

private theorem dist_mul_left_free (u v w : FreeGroup (Fin n)) :
    dist (u * v) (u * w) = dist v w := by
  apply le_antisymm
  · obtain ⟨L, hL, rfl⟩ := exists_length_eq_dist v w
    rw [← hL, ← mul_assoc]
    exact dist_mul_mk_le _ _
  · obtain ⟨L, hL, h⟩ := exists_length_eq_dist (u * v) (u * w)
    rw [mul_assoc, mul_right_inj] at h
    rw [← hL, h]
    exact dist_mul_mk_le _ _

/-- Left multiplication, as a homomorphism to the isometry group. -/
private noncomputable def leftIso :
    FreeGroup (Fin n) →* FreeGroup (Fin n) ≃ᵢ FreeGroup (Fin n) where
  toFun u := ⟨Equiv.mulLeft u, Isometry.of_dist_eq fun v w => dist_mul_left_free u v w⟩
  map_one' := by ext v; exact one_mul v
  map_mul' u v := by ext w; exact mul_assoc u v w

private theorem leftIso_apply (u v : FreeGroup (Fin n)) : leftIso u v = u * v := rfl

/-! ### Automata acting on free groups -/

/-- The inverse of a signed letter. -/
private def bar {ι : Type*} (x : ι × Bool) : ι × Bool := (x.1, !x.2)

section Automaton

variable {m : ℕ} (δ : Fin m × Bool → Fin n × Bool → (Fin n × Bool) × (Fin m × Bool))

/-- The output of the automaton `δ` started in the state `s` on a word. -/
private def run : Fin m × Bool → List (Fin n × Bool) → List (Fin n × Bool)
  | _, [] => []
  | s, x :: L => (δ s x).1 :: run (δ s x).2 L

/-- The state of the automaton `δ` started in the state `s` after reading a word. -/
private def after : Fin m × Bool → List (Fin n × Bool) → Fin m × Bool
  | s, [] => s
  | s, x :: L => after (δ s x).2 L

private theorem run_append (s : Fin m × Bool) (L M : List (Fin n × Bool)) :
    run δ s (L ++ M) = run δ s L ++ run δ (after δ s L) M := by
  induction L generalizing s with
  | nil => rfl
  | cons x L ih => simp only [List.cons_append, run, after, ih]

private theorem length_run (s : Fin m × Bool) (L : List (Fin n × Bool)) :
    (run δ s L).length = L.length := by
  induction L generalizing s with
  | nil => rfl
  | cons x L ih => simp only [run, List.length_cons, ih]

/-- The conditions on an automaton under which its states act on the free group: the outputs of
inverse letters cancel, and the state `bar s` undoes the state `s`. -/
private structure IsReversible : Prop where
  cancel : ∀ s x, δ (δ s x).2 (bar x) = (bar (δ s x).1, s)
  inverse : ∀ s x, δ (bar s) (δ s x).1 = (x, bar (δ s x).2)

variable {δ}

private theorem run_bar_run (h : IsReversible δ) (s : Fin m × Bool) (L : List (Fin n × Bool)) :
    run δ (bar s) (run δ s L) = L := by
  induction L generalizing s with
  | nil => rfl
  | cons x L ih => simp only [run, h.inverse, ih]

/-- The action of a state on the free group. -/
private def act (h : IsReversible δ) (s : Fin m × Bool) :
    FreeGroup (Fin n) → FreeGroup (Fin n) :=
  Quot.lift (fun L => mk (run δ s L)) fun _ _ hst => by
    obtain @⟨L, M, a, b⟩ := hst
    have hc := h.cancel (after δ s L) (a, b)
    simp only [bar] at hc
    rw [run_append, run_append]
    simp only [run, hc]
    exact Quot.sound Red.Step.not

private theorem act_mk (h : IsReversible δ) (s : Fin m × Bool) (L : List (Fin n × Bool)) :
    act h s (mk L) = mk (run δ s L) := rfl

private theorem act_bar_act (h : IsReversible δ) (s : Fin m × Bool) (u : FreeGroup (Fin n)) :
    act h (bar s) (act h s u) = u := by
  rw [← mk_toWord (x := u), act_mk, act_mk, run_bar_run h]

private theorem act_act_bar (h : IsReversible δ) (s : Fin m × Bool) (u : FreeGroup (Fin n)) :
    act h s (act h (bar s) u) = u := by
  have := act_bar_act h (bar s) u
  rwa [show bar (bar s) = s from Prod.ext rfl (Bool.not_not _)] at this

private theorem dist_act_le (h : IsReversible δ) (s : Fin m × Bool) (u v : FreeGroup (Fin n)) :
    dist (act h s u) (act h s v) ≤ dist u v := by
  obtain ⟨M, hM, rfl⟩ := exists_length_eq_dist u v
  rw [← hM, ← mk_toWord (x := u), mul_mk, act_mk, act_mk, run_append, ← mul_mk]
  refine (dist_mul_mk_le _ _).trans ?_
  rw [length_run]

/-- The action of a state on the free group, as an isometry. -/
private noncomputable def actIso (h : IsReversible δ) (s : Fin m × Bool) :
    FreeGroup (Fin n) ≃ᵢ FreeGroup (Fin n) where
  toFun := act h s
  invFun := act h (bar s)
  left_inv := act_bar_act h s
  right_inv := act_act_bar h s
  isometry_toFun := Isometry.of_dist_eq fun u v =>
    le_antisymm (dist_act_le h s u v) (by
      simpa only [act_bar_act] using dist_act_le h (bar s) (act h s u) (act h s v))

private theorem actIso_apply (h : IsReversible δ) (s : Fin m × Bool) (u : FreeGroup (Fin n)) :
    actIso h s u = act h s u := rfl

private theorem actIso_bar (h : IsReversible δ) (s : Fin m × Bool) :
    actIso h (bar s) = (actIso h s)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one]
  ext u
  exact act_bar_act h s u

end Automaton

end FreeGroup

/-! ### The square complex group -/

section SquareComplex

open FreeGroup (mk mul_mk one_eq_mk mk_toWord)

/-- The 35 squares of a complete square complex with one vertex. It has seven horizontal loops,
numbered `0, …, 6` and called `x₀, y₀, x₁, y₁, x₂, y₂, t` below, and five vertical loops, numbered
`0, …, 4` and called `p, q, r, c, d`; a letter `(i, true)` is a loop and `(i, false)` its inverse.
The entry `(b, x, x', b')` is the square with the relation `b * x = x' * b'`. The first eighteen
squares are three copies of the Aleshin automaton. -/
private def squares :
    List ((Fin 5 × Bool) × (Fin 7 × Bool) × (Fin 7 × Bool) × (Fin 5 × Bool)) :=
  let x₀ := (0, true); let y₀ := (1, true); let x₁ := (2, true); let y₁ := (3, true)
  let x₂ := (4, true); let y₂ := (5, true); let t := (6, true)
  let p := (0, true); let q := (1, true); let r := (2, true); let c := (3, true); let d := (4, true)
  [(p, x₀, y₀, q), (p, y₀, x₀, r), (q, x₀, y₀, r), (q, y₀, x₀, q), (r, x₀, x₀, p), (r, y₀, y₀, p),
    (p, x₁, y₁, q), (p, y₁, x₁, r), (q, x₁, y₁, r), (q, y₁, x₁, q), (r, x₁, x₁, p), (r, y₁, y₁, p),
    (p, x₂, y₂, q), (p, y₂, x₂, r), (q, x₂, y₂, r), (q, y₂, x₂, q), (r, x₂, x₂, p), (r, y₂, y₂, p),
    (p, t, t, d), (q, t, t, q), (r, t, t, r), (d, t, t, p),
    (d, x₀, x₀, c), (c, x₀, x₀, (4, false)),
    (c, x₁, y₀, c), (c, y₀, t, c), (c, t, (2, false), c), (c, y₁, y₁, c), (c, x₂, x₂, c),
    (c, y₂, y₂, c),
    (d, x₁, x₁, d), (d, y₀, y₁, d), (d, y₁, x₂, d), (d, x₂, y₀, d), (d, y₂, y₂, d)]

/-- The unique square with a given corner: `sqA b x = (x', b')` when `b * x = x' * b'`, where the
square may be read from any of its four corners. -/
private def sqA (b : Fin 5 × Bool) (x : Fin 7 × Bool) : (Fin 7 × Bool) × (Fin 5 × Bool) :=
  (squares.findSome? fun s =>
    if b = s.1 ∧ x = s.2.1 then some (s.2.2.1, s.2.2.2)
    else if b = s.2.2.2 ∧ x = bar s.2.1 then some (bar s.2.2.1, s.1)
    else if b = bar s.1 ∧ x = s.2.2.1 then some (s.2.1, bar s.2.2.2)
    else if b = bar s.2.2.2 ∧ x = bar s.2.2.1 then some (bar s.2.1, bar s.1)
    else none).getD (x, b)

/-- The same squares with the two directions exchanged: `sqB x b = (b', x')` when
`x * b = b' * x'`. -/
private def sqB (x : Fin 7 × Bool) (b : Fin 5 × Bool) : (Fin 5 × Bool) × (Fin 7 × Bool) :=
  (bar (sqA (bar b) (bar x)).2, bar (sqA (bar b) (bar x)).1)

private theorem sqA_reversible : IsReversible sqA := ⟨by decide +kernel, by decide +kernel⟩

private theorem sqB_reversible : IsReversible sqB := ⟨by decide +kernel, by decide +kernel⟩

private theorem sqB_sqA : ∀ b x, sqB (sqA b x).1 (sqA b x).2 = (b, x) := by decide +kernel

private theorem sqA_of_mem : ∀ s ∈ squares, sqA s.1 s.2.1 = (s.2.2.1, s.2.2.2) := by
  decide +kernel

/-- The relators `b * x * (x' * b')⁻¹` of all corners of the square complex. -/
private def rels : Set (FreeGroup (Fin 7 ⊕ Fin 5)) :=
  {r | ∃ b x, r = mk [(.inr b.1, b.2)] * mk [(.inl x.1, x.2)] *
    (mk [(.inl (sqA b x).1.1, (sqA b x).1.2)] * mk [(.inr (sqA b x).2.1, (sqA b x).2.2)])⁻¹}

/-- The fundamental group of the square complex. -/
private abbrev Γ : Type := PresentedGroup rels

/-- The element of `Γ` given by a signed horizontal letter. -/
private def lA (x : Fin 7 × Bool) : Γ := PresentedGroup.mk rels (mk [(.inl x.1, x.2)])

/-- The element of `Γ` given by a signed vertical letter. -/
private def lB (b : Fin 5 × Bool) : Γ := PresentedGroup.mk rels (mk [(.inr b.1, b.2)])

private theorem lB_mul_lA (b : Fin 5 × Bool) (x : Fin 7 × Bool) :
    lB b * lA x = lA (sqA b x).1 * lB (sqA b x).2 := by
  have h := PresentedGroup.one_of_mem (rels := rels) ⟨b, x, rfl⟩
  rw [map_mul, map_mul, map_inv, map_mul, mul_inv_eq_one] at h
  exact h

private theorem lA_bar (x : Fin 7 × Bool) : lA (bar x) = (lA x)⁻¹ := by
  rw [lA, lA, ← map_inv]
  rfl

private theorem lB_bar (b : Fin 5 × Bool) : lB (bar b) = (lB b)⁻¹ := by
  rw [lB, lB, ← map_inv]
  rfl

/-- The universal property of `Γ`, in terms of signed letters. -/
private theorem exists_hom {H : Type*} [Group H] (α : Fin 7 × Bool → H) (β : Fin 5 × Bool → H)
    (hα : ∀ x, α (bar x) = (α x)⁻¹) (hβ : ∀ b, β (bar b) = (β b)⁻¹)
    (h : ∀ b x, β b * α x = α (sqA b x).1 * β (sqA b x).2) :
    ∃ φ : Γ →* H, (∀ x, φ (lA x) = α x) ∧ ∀ b, φ (lB b) = β b := by
  let f : Fin 7 ⊕ Fin 5 → H := Sum.elim (fun i => α (i, true)) fun i => β (i, true)
  have hA (x : Fin 7 × Bool) : FreeGroup.lift f (mk [(.inl x.1, x.2)]) = α x := by
    obtain ⟨i, s⟩ := x
    cases s
    · simpa [f, bar] using (hα (i, true)).symm
    · simp [f]
  have hB (b : Fin 5 × Bool) : FreeGroup.lift f (mk [(.inr b.1, b.2)]) = β b := by
    obtain ⟨i, s⟩ := b
    cases s
    · simpa [f, bar] using (hβ (i, true)).symm
    · simp [f]
  have hr : ∀ r ∈ rels, FreeGroup.lift f r = 1 := by
    rintro _ ⟨b, x, rfl⟩
    rw [map_mul, map_mul, map_inv, map_mul, hA, hB, hA, hB, h, mul_inv_cancel]
  exact ⟨PresentedGroup.toGroup hr, hA, hB⟩

/-- The action of `Γ` on the horizontal free group: horizontal letters act by left multiplication
and vertical letters through the automaton `sqA`. -/
private theorem exists_actionA : ∃ φ : Γ →* FreeGroup (Fin 7) ≃ᵢ FreeGroup (Fin 7),
    (∀ x, φ (lA x) = leftIso (mk [x])) ∧ ∀ b, φ (lB b) = actIso sqA_reversible b := by
  refine exists_hom _ _ (fun x => ?_) (actIso_bar _) fun b x => ?_
  · rw [← map_inv]
    rfl
  · ext u
    rw [← mk_toWord (x := u)]
    rfl

/-- The action of `Γ` on the vertical free group: vertical letters act by left multiplication and
horizontal letters through the automaton `sqB`. -/
private theorem exists_actionB : ∃ ψ : Γ →* FreeGroup (Fin 5) ≃ᵢ FreeGroup (Fin 5),
    (∀ x, ψ (lA x) = actIso sqB_reversible x) ∧ ∀ b, ψ (lB b) = leftIso (mk [b]) := by
  refine exists_hom _ _ (actIso_bar _) (fun b => ?_) fun b x => ?_
  · rw [← map_inv]
    rfl
  · ext u
    rw [← mk_toWord (x := u)]
    change mk (b :: run sqB x u.toWord) = mk (run sqB (sqA b x).1 ((sqA b x).2 :: u.toWord))
    rw [run, sqB_sqA]

/-- The horizontal free group in `Γ`. -/
private def jA : FreeGroup (Fin 7) →* Γ := FreeGroup.lift fun i => lA (i, true)

/-- The vertical free group in `Γ`. -/
private def jB : FreeGroup (Fin 5) →* Γ := FreeGroup.lift fun i => lB (i, true)

private theorem jA_cons (x : Fin 7 × Bool) (L : List (Fin 7 × Bool)) :
    jA (mk (x :: L)) = lA x * jA (mk L) := by
  obtain ⟨i, s⟩ := x
  have h : jA (mk [(i, s)]) = lA (i, s) := by
    cases s
    · simpa [jA, bar] using (lA_bar (i, true)).symm
    · simp [jA]
  rw [← h, ← map_mul, mul_mk, List.singleton_append]

private theorem jB_cons (b : Fin 5 × Bool) (L : List (Fin 5 × Bool)) :
    jB (mk (b :: L)) = lB b * jB (mk L) := by
  obtain ⟨i, s⟩ := b
  have h : jB (mk [(i, s)]) = lB (i, s) := by
    cases s
    · simpa [jB, bar] using (lB_bar (i, true)).symm
    · simp [jB]
  rw [← h, ← map_mul, mul_mk, List.singleton_append]

private theorem lB_mul_jA (b : Fin 5 × Bool) (L : List (Fin 7 × Bool)) :
    ∃ M b', lB b * jA (mk L) = jA (mk M) * lB b' := by
  induction L generalizing b with
  | nil => exact ⟨[], b, by rw [← one_eq_mk, map_one, mul_one, one_mul]⟩
  | cons x L ih =>
    obtain ⟨M, b', h⟩ := ih (sqA b x).2
    exact ⟨(sqA b x).1 :: M, b', by
      rw [jA_cons, ← mul_assoc, lB_mul_lA, mul_assoc, h, jA_cons, mul_assoc]⟩

/-- Every element of `Γ` is a horizontal element times a vertical one. -/
private theorem exists_eq_jA_mul_jB (g : Γ) : ∃ u v, g = jA u * jB v := by
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective rels g
  rw [← mk_toWord (x := w)]
  generalize w.toWord = L
  induction L with
  | nil => exact ⟨1, 1, by rw [← one_eq_mk, map_one, map_one, map_one, one_mul]⟩
  | cons a L ih =>
    obtain ⟨u, v, h⟩ := ih
    rw [← mk_toWord (x := u), ← mk_toWord (x := v)] at h
    rw [← List.singleton_append, ← mul_mk, map_mul, h]
    obtain ⟨i | i, s⟩ := a
    · refine ⟨mk ((i, s) :: u.toWord), mk v.toWord, ?_⟩
      rw [jA_cons, mul_assoc]
      rfl
    · obtain ⟨M, b', hM⟩ := lB_mul_jA (i, s) u.toWord
      refine ⟨mk M, mk (b' :: v.toWord), ?_⟩
      rw [jB_cons, ← mul_assoc, ← mul_assoc, ← hM]
      rfl

/-- **Torsion quotients collapse.** If the image of the vertical loop `p` under a homomorphism
`π` has finite order, then all horizontal letters have the same image `α`, all vertical letters
have the same image `β`, and `α * α = β * β = 1`. -/
private theorem exists_collapse {Q : Type*} [Group Q] (π : Γ →* Q) {k : ℕ} (hk : 0 < k)
    (hp : π (lB (0, true)) ^ k = 1) :
    ∃ α β : Q, α * α = 1 ∧ β * β = 1 ∧ (∀ i, π (lA (i, true)) = α) ∧
      ∀ i, π (lB (i, true)) = β := by
  have H : ∀ s ∈ squares, π (lB s.1) * π (lA s.2.1) = π (lA s.2.2.1) * π (lB s.2.2.2) := by
    intro s hs
    rw [← map_mul, ← map_mul, lB_mul_lA, sqA_of_mem s hs]
  have inv_a : π (lA (2, false)) = (π (lA (2, true)))⁻¹ := by
    rw [← map_inv, ← lA_bar]; rfl
  have inv_b : π (lB (4, false)) = (π (lB (4, true)))⁻¹ := by
    rw [← map_inv, ← lB_bar]; rfl
  simp only [squares, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true, inv_a, inv_b] at H
  generalize hx₀ : π (lA (0, true)) = x₀, hy₀ : π (lA (1, true)) = y₀,
    hx₁ : π (lA (2, true)) = x₁, hy₁ : π (lA (3, true)) = y₁, hx₂ : π (lA (4, true)) = x₂,
    hy₂ : π (lA (5, true)) = y₂, ht : π (lA (6, true)) = t, hp' : π (lB (0, true)) = p,
    hq : π (lB (1, true)) = q, hr : π (lB (2, true)) = r, hc : π (lB (3, true)) = c,
    hd : π (lB (4, true)) = d at H hp
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    -, -, -, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, -, -⟩ := H
  obtain ⟨w, hw⟩ := exists_eq_mul_of_pow_eq_one (x := ![x₀, x₁, x₂]) (y := ![y₀, y₁, y₂])
    (p := p) (q := q) (r := r)
    (fun i => by fin_cases i; exacts [h1, h7, h13])
    (fun i => by fin_cases i; exacts [h2, h8, h14])
    (fun i => by fin_cases i; exacts [h3, h9, h15])
    (fun i => by fin_cases i; exacts [h4, h10, h16])
    (fun i => by fin_cases i; exacts [h5, h11, h17])
    (fun i => by fin_cases i; exacts [h6, h12, h18]) hk hp
  have w0 : x₀ = y₀ * w := hw 0
  have w1 : x₁ = y₁ * w := hw 1
  have w2 : x₂ = y₂ * w := hw 2
  -- The horizontal letters: `c` commutes with `x₂` and `y₂`, hence with `w`.
  have cw : c * w = w * c := mul_left_cancel (a := y₂) (by
    rw [← mul_assoc, ← h30, mul_assoc, ← w2, h29, w2, mul_assoc])
  have e1 : y₀ = x₁ := mul_right_cancel (b := c) (by
    rw [← h25, w1, ← mul_assoc, h28, mul_assoc, cw, mul_assoc])
  have e2 : t = x₁ := mul_right_cancel (b := c) (by rw [← h26, e1, h25, e1])
  have e3 : x₁⁻¹ = x₁ := mul_right_cancel (b := c) (by rw [← h27, e2, h25, e1])
  have e4 : y₁ = x₁ := mul_right_cancel (b := d) (by rw [← h32, e1, h31])
  have e5 : x₂ = x₁ := mul_right_cancel (b := d) (by rw [← h33, e4, h31])
  have e6 : w = 1 := by
    rw [e4] at w1
    exact mul_eq_left.1 w1.symm
  have e7 : y₂ = x₁ := by rw [← e5, w2, e6, mul_one]
  have e8 : x₀ = x₁ := by rw [w0, e6, mul_one, e1]
  -- The vertical letters.
  rw [e4] at h7 h9 h10
  rw [e2] at h22
  rw [e8] at h23 h24
  have f1 : p = q := mul_right_cancel (h7.trans h10.symm)
  have f2 : r = p := (mul_left_cancel (h9.symm.trans h10)).trans f1.symm
  have hcomm : p * x₁ = x₁ * p := by rw [h7, f1]
  have f3 : d = p := mul_right_cancel (h22.trans hcomm.symm)
  have f4 : c = p := mul_left_cancel (h23.symm.trans h22)
  have f5 : p = p⁻¹ := mul_left_cancel (a := x₁) (by rw [← hcomm, ← f3, ← h24, f3, f4])
  refine ⟨x₁, p, mul_eq_one_iff_eq_inv.2 e3.symm, mul_eq_one_iff_eq_inv.2 f5, fun i => ?_,
    fun i => ?_⟩
  · fin_cases i
    exacts [hx₀.trans e8, hy₀.trans e1, hx₁, hy₁.trans e4, hx₂.trans e5, hy₂.trans e7,
      ht.trans e2]
  · fin_cases i
    exacts [hp', hq.trans f1.symm, hr.trans f2, hc.trans f4, hd.trans f3]

end SquareComplex

/-! ### The group and its actions -/

section Assembly

/-- The normal subgroup of `Γ` generated by the square of the vertical loop `p`. -/
private def core : Subgroup Γ := Subgroup.normalClosure {lB (0, true) ^ 2}

private instance instNormalCore : core.Normal := Subgroup.normalClosure_normal

/-- All positive even powers of `p` have the same normal closure. -/
private theorem core_le {k : ℕ} (hk : 0 < k) :
    core ≤ Subgroup.normalClosure {lB (0, true) ^ (2 * k)} := by
  refine Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 ?_)
  have hp : QuotientGroup.mk' (Subgroup.normalClosure {lB (0, true) ^ (2 * k)})
      (lB (0, true)) ^ (2 * k) = 1 := by
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl)
  obtain ⟨α, β, -, hβ, -, hb⟩ := exists_collapse _ (Nat.mul_pos two_pos hk) hp
  refine (QuotientGroup.eq_one_iff _).1 ?_
  change QuotientGroup.mk' _ (lB (0, true) ^ 2) = 1
  rw [map_pow, hb 0, pow_two, hβ]

private instance instFiniteQuotientCore : Finite (Γ ⧸ core) := by
  have hp : QuotientGroup.mk' core (lB (0, true)) ^ 2 = 1 := by
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl)
  obtain ⟨α, β, hα, hβ, ha, hb⟩ := exists_collapse _ two_pos hp
  have two {γ : Γ ⧸ core} (hγ : γ * γ = 1) {n : ℕ} (j : FreeGroup (Fin n) →* Γ)
      (hj : ∀ i, QuotientGroup.mk' core (j (.of i)) = γ) (u : FreeGroup (Fin n)) :
      QuotientGroup.mk' core (j u) = 1 ∨ QuotientGroup.mk' core (j u) = γ := by
    have hinv : γ⁻¹ = γ := inv_eq_of_mul_eq_one_left hγ
    induction u using FreeGroup.induction_on with
    | one => left; rw [map_one, map_one]
    | of i => right; exact hj i
    | inv_of i _ => right; rw [map_inv, map_inv, hj, hinv]
    | mul u v hu hv =>
      rw [map_mul, map_mul]
      rcases hu with hu | hu <;> rcases hv with hv | hv <;> simp [hu, hv, hγ]
  have hsub : (Set.univ : Set (Γ ⧸ core)) ⊆ {1, β, α, α * β} := by
    intro g _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective core g
    obtain ⟨u, v, rfl⟩ := exists_eq_jA_mul_jB g
    rw [map_mul]
    rcases two hα jA (fun i => by simpa [jA] using ha i) u with hu | hu <;>
      rcases two hβ jB (fun i => by simpa [jB] using hb i) v with hv | hv <;> simp [hu, hv]
  exact Set.finite_univ_iff.1 ((Set.toFinite _).subset hsub)

private instance instFGCore : Group.FG core := by
  have : Group.FG Γ :=
    Group.fg_iff.2 ⟨_, PresentedGroup.closure_range_of rels, Set.finite_range _⟩
  have : core.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact Subgroup.fg_of_index_ne_zero core

/-- A subgroup of `core` containing all conjugates of some positive even power of `p` is
everything. -/
private theorem eq_top_of_conj_mem {k : ℕ} (hk : 0 < k) (P : Subgroup core)
    (h : ∀ g : Γ, ∃ n ∈ P, (n : Γ) = g * lB (0, true) ^ (2 * k) * g⁻¹) : P = ⊤ := by
  have hle : core ≤ P.map core.subtype := by
    refine (core_le hk).trans ((Subgroup.closure_le _).2 ?_)
    intro x hx
    obtain ⟨_, rfl, hc⟩ := Group.mem_conjugatesOfSet_iff.1 hx
    obtain ⟨g, rfl⟩ := isConj_iff.1 hc
    obtain ⟨n, hn, hng⟩ := h g
    exact ⟨n, hn, hng⟩
  refine eq_top_iff.2 fun n _ => ?_
  obtain ⟨m, hm, hmn⟩ := hle n.2
  rwa [← Subtype.ext hmn]

private theorem conj_mem_core (g : Γ) (k : ℕ) : g * lB (0, true) ^ (2 * k) * g⁻¹ ∈ core := by
  refine instNormalCore.conj_mem _ ?_ g
  rw [pow_mul]
  exact core.pow_mem (Subgroup.subset_normalClosure rfl) k

private theorem commutator_core : commutator core = ⊤ := by
  refine commutator_eq_top_of_divisible fun k hk a => ?_
  have hP : (powMonoidHom k : Group.Abelianization core →* _).range.comap
      Group.Abelianization.of = ⊤ := by
    refine eq_top_of_conj_mem hk _ fun g => ?_
    refine ⟨⟨g * lB (0, true) ^ (2 * 1) * g⁻¹, conj_mem_core g 1⟩ ^ k, ?_, ?_⟩
    · exact ⟨Group.Abelianization.of _, (map_pow _ _ _).symm⟩
    · rw [Subgroup.coe_pow, conj_pow, ← pow_mul, mul_one]
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective a
  have hn : n ∈ (powMonoidHom k : Group.Abelianization core →* _).range.comap
      Group.Abelianization.of := by rw [hP]; trivial
  exact hn

/-- The direct powers of `core` are generated by a bounded number of elements. -/
private theorem exists_rank_bound : ∃ C : ℕ, ∀ n : ℕ, ∃ s : Finset (Fin n → core),
    s.card ≤ C ∧ Subgroup.closure (s : Set (Fin n → core)) = ⊤ := by
  obtain ⟨S, hS, hfin⟩ := Group.fg_iff.1 instFGCore
  have := Fintype.ofFinite (Γ ⧸ core)
  let v (τ : Γ ⧸ core) (i : ℕ) : core := ⟨τ.out * lB (0, true) ^ (2 * i) * τ.out⁻¹,
    conj_mem_core _ _⟩
  refine ⟨_, exists_finset_closure_pi_eq_top commutator_core
    (S := hfin.toFinset) (by rwa [hfin.coe_toFinset]) v fun i j hij => ?_⟩
  refine eq_top_of_conj_mem (Nat.sub_pos_of_lt hij) _ fun g => ?_
  let τ : Γ ⧸ core := g
  have hg : g * τ.out⁻¹ ∈ core := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      QuotientGroup.out_eq', mul_inv_cancel]
  refine ⟨(⟨_, hg⟩ : core) * ((v τ i)⁻¹ * v τ j) * (⟨_, hg⟩ : core)⁻¹,
    Subgroup.normalClosure_normal.conj_mem _ (Subgroup.subset_normalClosure
      (Set.mem_range_self τ)) _, ?_⟩
  have hpow : lB (0, true) ^ (2 * j) =
      lB (0, true) ^ (2 * i) * lB (0, true) ^ (2 * (j - i)) := by
    rw [← pow_add]
    congr 1
    omega
  simp only [v, Subgroup.coe_mul, Subgroup.coe_inv, hpow]
  group

/-- `core` acts geometrically on a proper CAT(0) space, the Euclidean product of two trees. -/
private theorem exists_core_action :
    ∃ (X : Type) (_ : MetricSpace X) (_ : ProperSpace X) (_ : MulAction core X),
      IsCATZero X ∧ IsIsometricSMul core X ∧ ProperlyDiscontinuousSMul core X ∧
        ∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ g : core, x ∈ (fun y => g • y) '' K := by
  obtain ⟨φ, hφA, hφB⟩ := exists_actionA
  obtain ⟨ψ, hψA, hψB⟩ := exists_actionB
  have φA (u v : FreeGroup (Fin 7)) : φ (jA u) v = u * v := by
    have h : φ.comp jA = leftIso := FreeGroup.ext_hom _ _ fun i => by
      rw [MonoidHom.comp_apply, jA, FreeGroup.lift_apply_of]
      exact hφA (i, true)
    exact congrArg (· v) (DFunLike.congr_fun h u)
  have ψB (u v : FreeGroup (Fin 5)) : ψ (jB u) v = u * v := by
    have h : ψ.comp jB = leftIso := FreeGroup.ext_hom _ _ fun i => by
      rw [MonoidHom.comp_apply, jB, FreeGroup.lift_apply_of]
      exact hψB (i, true)
    exact congrArg (· v) (DFunLike.congr_fun h u)
  have φB (v : FreeGroup (Fin 5)) : φ (jB v) 1 = 1 := by
    induction v using FreeGroup.induction_on with
    | one => rw [map_one jB, map_one φ]; rfl
    | of i => rw [jB, FreeGroup.lift_apply_of, hφB]; rfl
    | inv_of i h =>
      have hi := IsometryEquiv.inv_apply_self (φ (jB (.of i))) 1
      rwa [h, ← map_inv, ← map_inv] at hi
    | mul u v hu hv => rw [map_mul, map_mul, IsometryEquiv.mul_apply, hv, hu]
  have base_inj : Function.Injective fun g : Γ => (φ g 1, ψ g 1) := by
    intro g h hgh
    obtain ⟨u, v, huv⟩ := exists_eq_jA_mul_jB (h⁻¹ * g)
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hgh
    have hA : φ (h⁻¹ * g) 1 = 1 := by
      rw [map_mul, map_inv]
      exact (congrArg _ h1).trans (IsometryEquiv.inv_apply_self _ _)
    have hB : ψ (h⁻¹ * g) 1 = 1 := by
      rw [map_mul, map_inv]
      exact (congrArg _ h2).trans (IsometryEquiv.inv_apply_self _ _)
    have hu : u = 1 := by
      rw [huv, map_mul, IsometryEquiv.mul_apply, φB, φA, mul_one] at hA
      exact hA
    have hv : v = 1 := by
      rw [huv, hu, map_one jA, one_mul, ψB, mul_one] at hB
      exact hB
    rw [hu, hv, map_one, map_one, one_mul, inv_mul_eq_one] at huv
    exact huv.symm
  have base_surj (v : FreeGroup (Fin 7)) (w : FreeGroup (Fin 5)) :
      ∃ g : Γ, φ g 1 = v ∧ ψ g 1 = w := by
    refine ⟨jA v * jB ((ψ (jA v))⁻¹ w), ?_, ?_⟩
    · rw [map_mul, IsometryEquiv.mul_apply, φB, φA, mul_one]
    · rw [map_mul, IsometryEquiv.mul_apply, ψB, mul_one, IsometryEquiv.apply_inv_self]
  obtain ⟨R₁, hR₁⟩ := (Set.finite_range fun τ : Γ ⧸ core => dist (φ τ.out 1) 1).bddAbove
  obtain ⟨R₂, hR₂⟩ := (Set.finite_range fun τ : Γ ⧸ core => dist (ψ τ.out 1) 1).bddAbove
  refine exists_geometric_action
    (HyperbolicGroupWanted.freeGroup_isDeltaHyperbolic_zero _)
    (HyperbolicGroupWanted.freeGroup_isDeltaHyperbolic_zero _)
    hasUnitSteps_free hasUnitSteps_free finite_ball_free finite_ball_free
    (φ.comp core.subtype) (ψ.comp core.subtype) 1 1 (fun r => ?_)
    (R := max R₁ R₂) fun v w => ?_
  · exact ((finite_ball_free 1 r).prod (finite_ball_free 1 r)).preimage
      (base_inj.comp Subtype.val_injective).injOn
  · obtain ⟨g, rfl, rfl⟩ := base_surj v w
    have hg : g * (g : Γ ⧸ core).out⁻¹ ∈ core := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
        QuotientGroup.out_eq', mul_inv_cancel]
    have key {n : ℕ} (χ : Γ →* FreeGroup (Fin n) ≃ᵢ FreeGroup (Fin n)) :
        dist (χ (g * (g : Γ ⧸ core).out⁻¹) 1) (χ g 1) = dist (χ (g : Γ ⧸ core).out 1) 1 := by
      have h : χ g 1 = χ (g * (g : Γ ⧸ core).out⁻¹) (χ (g : Γ ⧸ core).out 1) := by
        rw [← IsometryEquiv.mul_apply, ← map_mul, inv_mul_cancel_right]
      rw [h, IsometryEquiv.dist_eq, dist_comm]
    exact ⟨⟨_, hg⟩, (key φ).trans_le ((hR₁ ⟨_, rfl⟩).trans (le_max_left _ _)),
      (key ψ).trans_le ((hR₂ ⟨_, rfl⟩).trans (le_max_right _ _))⟩

private theorem nontrivial_core : Nontrivial core := by
  obtain ⟨ψ, -, hψ⟩ := exists_actionB
  refine ⟨⟨⟨lB (0, true) ^ 2, Subgroup.subset_normalClosure rfl⟩, 1, fun h => ?_⟩⟩
  have h1 : lB (0, true) ^ 2 = 1 := congrArg Subtype.val h
  have h2 := congrArg (fun g => ψ g 1) h1
  simp only [map_pow, hψ, map_one] at h2
  rw [← map_pow, leftIso_apply] at h2
  exact absurd h2 (by decide)

end Assembly

/--
Resolved true: the Burger–Mozes groups are infinite simple fundamental groups of compact
non-positively curved square complexes, so they act freely, cocompactly and by isometries on the
CAT(0) universal cover (a product of two trees); Bridson (Section 3.2, from Wiegold–Wilson) records
that `d(Γⁿ) ≤ d(Γ) + 1` for all `n`, so `rank(Γⁿ)` stays bounded and the conjecture of Q 1.16 fails
for these CAT(0) groups. Source: M. Bestvina, Questions in Geometric Group Theory (updated July
2004), Q 1.17 (Dani Wise), https://www.math.utah.edu/~bestvina/eprints/questions-updated.pdf;
resolution: M. R. Bridson, Concise presentations of direct products, Proc. Amer. Math. Soc. 150
(2022), no. 4, 1361-1368, arXiv:1710.05904; M. Burger and S. Mozes, Lattices in product of trees,
Publ. Math. IHÉS 92 (2000); J. Wiegold and J. S. Wilson, Growth sequences of finitely generated
groups, Arch. Math. 30 (1978), Bridson, Section 3.2 (Infinite simple groups): the Burger–Mozes
groups Γ = π₁X (X a compact non-positively curved square complex) are infinite simple, and by
Theorem 1.1(2),(5) Γⁿ has a finite presentation with at most d(Γ) + 1 generators for all n,
https://arxiv.org/abs/1710.05904.
-/
public theorem catZeroGroupWithBoundedPowerRank_holds : catZeroGroupWithBoundedPowerRank := by
  obtain ⟨X, mX, pX, aX, hcat, hiso, hpd, hcc⟩ := exists_core_action
  exact ⟨core, inferInstance, X, mX, pX, aX, hcat, hiso, hpd, hcc, nontrivial_core,
    exists_rank_bound⟩

end MathlibExt.GroupTheory.CATZeroGroupBoundedPowerRankAMR10Problem0117Wanted
