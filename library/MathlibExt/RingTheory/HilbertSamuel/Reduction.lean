/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Nakayama
import MathlibExt.RingTheory.Length.FiniteColength

/-!
# Colength growth and reductions of the maximal ideal

We count generators by interpolating on finite grids in the residue field. If none of the
linear changes of generators allows us to drop a generator, products of linear forms separate
the grid points in each sufficiently high power. This gives a lower bound on colengths which
contradicts the upper bound obtained from a system of parameters.
-/

open Order IsLocalRing

namespace Ideal

variable {R : Type*} [CommRing R]

private lemma coheight_le_add {A B : Ideal R} (x : R) (hx : ∀ y ∈ B, y * x ∈ A) :
    coheight A ≤ coheight B + coheight (A ⊔ span {x}) := by
  let C := A ⊔ span {x}
  let f : R →ₗ[R] C := (LinearMap.mulRight R x).codRestrict C fun y =>
    show y * x ∈ C from (le_sup_right : span {x} ≤ C) (mem_span_singleton'.mpr ⟨y, rfl⟩)
  let g := B.mapQ (Submodule.comap C.subtype A) f (show B ≤ _ from fun y hy => hx y hy)
  rw [← Module.length_quotient, ← Module.length_quotient, ← Module.length_quotient,
    Submodule.length_quotient_eq_add_of_le A C le_sup_left]
  refine add_le_add ?_ le_rfl
  apply Module.length_le_of_surjective g
  intro z
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp z.2
  obtain ⟨y, rfl⟩ := mem_span_singleton'.mp hb
  refine ⟨Submodule.Quotient.mk y, ?_⟩
  change Submodule.Quotient.mk (f y) = Submodule.Quotient.mk z
  rw [Submodule.Quotient.eq]
  change y * x - z.val ∈ A
  rw [← hab, sub_add_cancel_right]
  exact A.neg_mem ha

/-- Pascal's recurrence bounds the colength of a power of an `r`-generated ideal `I`,
including after adding a fixed ideal `B`. -/
public theorem coheight_sup_pow_le_choose {r : ℕ} (x : Fin r → R) (B : Ideal R) (n : ℕ) :
    coheight (B ⊔ span (Set.range x) ^ (n + 1)) ≤
      ((n + r).choose r : ℕ∞) * coheight (B ⊔ span (Set.range x)) := by
  induction r generalizing B n with
  | zero => simp
  | succ r ih =>
    let A := span {x 0}
    let D := span (Set.range (Fin.tail x))
    have he : span (Set.range x) = A ⊔ D := by
      conv => lhs; rw [← Fin.cons_self_tail x, Fin.range_cons, Ideal.span_insert]
    rw [he]
    induction n with
    | zero => simp
    | succ n hn =>
      have hx : ∀ y ∈ B ⊔ (A ⊔ D) ^ (n + 1), y * x 0 ∈ B ⊔ (A ⊔ D) ^ (n + 1 + 1) := by
        intro y hy
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
        rw [add_mul, pow_succ]
        exact Submodule.add_mem_sup (B.mul_mem_right _ ha)
          (Ideal.mul_mem_mul hb ((le_sup_left : A ≤ A ⊔ D) (mem_span_singleton_self _)))
      refine (coheight_le_add _ hx).trans ?_
      rw [show n + 1 + (r + 1) = (n + (r + 1)).succ by omega, Nat.choose_succ_succ,
        Nat.cast_add, add_mul, add_comm (↑(_ : ℕ) * _ : ℕ∞)]
      refine add_le_add hn ?_
      have h := ih (Fin.tail x) (B ⊔ A) (n + 1)
      rw [sup_assoc (a := B) (b := A) (c := D), show n + 1 + r = n + (r + 1) by omega] at h
      refine le_trans (coheight_anti ?_) h
      rw [sup_right_comm B _ (span {x 0})]
      exact sup_le_sup_left (pow_le_pow_left' le_sup_right _) _

/-- For a Noetherian local ring of dimension `d`, the colengths of powers of the maximal
ideal satisfy a polynomial upper bound of degree `d`. -/
public theorem exists_coheight_pow_le [IsLocalRing R] [IsNoetherianRing R] {d : ℕ}
    (hd : ringKrullDim R = d) :
    ∃ C : ℕ, ∀ n : ℕ, coheight (maximalIdeal R ^ (n + 1)) ≤ ↑((n + d) ^ d * C) := by
  obtain ⟨s, hs, hcard⟩ := (maximalIdeal R).exists_finset_card_eq_height_of_isNoetherianRing
  have hsd : s.card = d := by
    have h : (s.card : WithBot ℕ∞) = d := by
      rw [← WithBot.coe_natCast, hcard, maximalIdeal_height_eq_ringKrullDim, hd]
    exact_mod_cast h
  subst d
  let I := span (s : Set R)
  have hI : I ≤ maximalIdeal R := hs.1.2
  have : IsArtinianRing (R ⧸ I) := quotient_artinian_of_mem_minimalPrimes_of_isLocalRing I hs
  have hfin : coheight I ≠ ⊤ := by
    rw [← Module.length_quotient, Module.length_eq_of_surjective (R := R ⧸ I)
      Ideal.Quotient.mk_surjective]
    exact Module.length_ne_top
  let x : Fin s.card → R := fun i => s.equivFin.symm i
  have hx : span (Set.range x) = I := by
    congr 1
    ext a
    exact ⟨by rintro ⟨i, rfl⟩; exact (s.equivFin.symm i).2,
      fun ha => ⟨s.equivFin ⟨a, ha⟩, by simp [x]⟩⟩
  refine ⟨(coheight I).toNat, fun n => ?_⟩
  have h := coheight_sup_pow_le_choose x ⊥ n
  rw [bot_sup_eq, bot_sup_eq, hx] at h
  rw [Nat.cast_mul, ENat.natCast_toNat_eq_self.mpr hfin]
  exact (coheight_anti (pow_le_pow_left' hI _)).trans (h.trans
    (mul_le_mul_left (by exact_mod_cast Nat.choose_le_pow _ _) _))

-- Distinct grid points give distinct steps of a chain in one graded piece.
private lemma count_steps {ι : Type*} [Fintype ι] (A B : Ideal R) (hAB : A ≤ B)
    (V H : ι → Ideal R) (hV : ∀ i, V i ≤ B) (hH : ∀ i, A ≤ H i)
    (hoff : ∀ i j, i ≠ j → V i ≤ H j) (hon : ∀ i, ¬V i ≤ H i) :
    coheight B + Fintype.card ι ≤ coheight A := by
  classical
  suffices ∀ s : Finset ι, coheight (A ⊔ s.sup V) + s.card ≤ coheight A by
    rw [← Finset.card_univ]
    exact (add_le_add (coheight_anti (sup_le hAB (Finset.sup_le fun i _ => hV i))) le_rfl).trans
      (this Finset.univ)
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h : A ⊔ s.sup V < A ⊔ (insert i s).sup V := by
      rw [Finset.sup_insert, sup_left_comm]
      refine lt_of_le_not_ge le_sup_right fun h => hon i ?_
      exact (le_sup_left.trans h).trans (sup_le (hH i)
        (Finset.sup_le fun j hj => hoff j i (by rintro rfl; exact hi hj)))
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_comm (s.card : ℕ∞),
      ← add_assoc]
    exact (add_le_add (coheight_add_one_le h) le_rfl).trans ih

-- Each factor either kills the product at the chosen point or is a generator there.
private lemma grid_product {ι : Type*} (J K : Ideal R) (f : ι → Ideal R)
    (hf : ∀ i, f i ≤ J) (s : Finset ι) (l : ℕ) :
    let V := (∏ i ∈ s, f i) * J ^ (l + 1)
    let n := s.card + l
    V ≤ J ^ (n + 1) ∧
      ((∃ i ∈ s, f i ≤ K) → V ≤ K * J ^ n) ∧
      ((∀ i ∈ s, J ≤ K ⊔ f i) → J ^ (n + 1) ≤ K * J ^ n ⊔ V) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    dsimp only at ih ⊢
    rw [Finset.card_insert_of_notMem hi, Nat.succ_add, Finset.prod_insert hi, mul_assoc,
      pow_succ' J (s.card + l + 1)]
    refine ⟨mul_le_mul' (hf i) ih.1, ?_, ?_⟩
    · rintro ⟨j, hj, hjK⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact mul_le_mul' hjK ih.1
      · rw [pow_succ' J (s.card + l), mul_left_comm K]
        exact mul_le_mul' (hf i) (ih.2.1 ⟨j, hj, hjK⟩)
    · intro h
      have hs := ih.2.2 fun j hj => h j (Finset.mem_insert_of_mem hj)
      refine (mul_le_mul' (h i (Finset.mem_insert_self i s)) le_rfl).trans ?_
      rw [Ideal.sup_mul]
      refine sup_le le_sup_left ((mul_le_mul' le_rfl hs).trans ?_)
      rw [Ideal.mul_sup, mul_left_comm (f i) K, pow_succ' J (s.card + l)]
      exact sup_le_sup_right (mul_le_mul' le_rfl (mul_le_mul' (hf i) le_rfl)) _

private lemma shear {r : ℕ} (x : R) (y t : Fin r → R) :
    span {x} ⊔ span (Set.range (fun i => y i - t i * x)) = span {x} ⊔ span (Set.range y) := by
  apply le_antisymm
  · refine sup_le le_sup_left (span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    exact Submodule.mem_sup.mpr ⟨_, mem_span_singleton'.mpr ⟨-t i, rfl⟩,
      _, subset_span (Set.mem_range_self i), by rw [neg_mul, add_comm, ← sub_eq_add_neg]⟩
  · refine sup_le le_sup_left (span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    exact Submodule.mem_sup.mpr ⟨_, mem_span_singleton'.mpr ⟨t i, rfl⟩,
      _, subset_span (Set.mem_range_self i), add_sub_cancel _ _⟩

private lemma grid_step [IsLocalRing R] [IsNoetherianRing R] [Infinite (IsLocalRing.ResidueField R)]
    {r : ℕ} (x : R) (y : Fin r → R) (J : Ideal R) (he : span {x} ⊔ span (Set.range y) = J)
    (hm : J ≤ maximalIdeal R)
    (hbad : ∀ (t : Fin r → R) (n : ℕ),
      ¬J ^ (n + 1) ≤ span (Set.range (fun i => y i - t i * x)) * J ^ n)
    (N l : ℕ) :
    coheight (J ^ (r * N + l + 1)) + ↑(N ^ r) ≤ coheight (J ^ (r * N + l + 1 + 1)) := by
  classical
  let e := Infinite.natEmbedding (IsLocalRing.ResidueField R)
  choose u hu using fun j : Fin N => residue_surjective (e j)
  let K (a : Fin r → Fin N) := span (Set.range fun i => y i - u (a i) * x)
  have hK (a) : span {x} ⊔ K a = J := (shear x y (u ∘ a)).trans he
  let f (a : Fin r → Fin N) (ij : Fin r × Fin N) :=
    if a ij.1 = ij.2 then J else span {y ij.1 - u ij.2 * x}
  have hf (a ij) : f a ij ≤ J := by
    dsimp only [f]
    split
    · exact le_rfl
    · rw [← hK (fun _ => ij.2)]
      apply le_trans _ le_sup_right
      exact (span_singleton_le_iff_mem _).mpr (subset_span (Set.mem_range_self ij.1))
  let n := r * N + l
  let V (a) := (∏ ij, f a ij) * J ^ (l + 1)
  have hgrid (a b) := grid_product J (K b) (f a) (hf a) Finset.univ l
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hgrid
  let H (a) := K a * J ^ n ⊔ J * J ^ (n + 1)
  rw [show N ^ r = Fintype.card (Fin r → Fin N) by simp]
  refine count_steps _ _ (Ideal.pow_le_pow_right (Nat.le_succ _)) V H
    (fun a => (hgrid a a).1) (fun a => ?_) (fun a b hab => ?_) (fun a ha => ?_)
  · rw [pow_succ' J (r * N + l + 1)]
    exact le_sup_right
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
    refine ((hgrid a b).2.1 ⟨(i, b i), Finset.mem_univ _, ?_⟩).trans le_sup_left
    simp only [f, ite_eq_right hi]
    exact (span_singleton_le_iff_mem _).mpr (subset_span (Set.mem_range_self i))
  · apply hbad (u ∘ a) n
    apply Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian _)
      (hm.trans (ringJacobson_eq_maximalIdeal R).ge)
    refine ((hgrid a a).2.2 ?_).trans (sup_le le_sup_left ha)
    rintro ⟨i, j⟩ -
    dsimp only [f]
    split
    · exact le_sup_right
    next hij =>
      have hunit : IsUnit (u (a i) - u j) := by
        rw [← notMem_maximalIdeal, ← residue_eq_zero_iff, map_sub, hu, hu, sub_eq_zero]
        exact fun h => hij (Fin.ext (e.injective h))
      rw [← hK a]
      refine sup_le ((span_singleton_le_iff_mem _).mpr ?_) le_sup_left
      apply (Ideal.unit_mul_mem_iff_mem _ hunit).mp
      rw [sub_mul]
      exact Submodule.mem_sup.mpr ⟨_, neg_mem (subset_span (Set.mem_range_self i) :
        y i - u (a i) * x ∈ K a), _, mem_span_singleton_self _, by abel⟩

private lemma grid_eliminate [IsLocalRing R] [IsNoetherianRing R]
    [Infinite (IsLocalRing.ResidueField R)]
    {d r C c : ℕ} (hdr : d ≤ r)
    (hg : ∀ n : ℕ, coheight (maximalIdeal R ^ (n + 1)) ≤ ↑((n + d) ^ d * C))
    (x : R) (y : Fin r → R) (J : Ideal R) (he : span {x} ⊔ span (Set.range y) = J)
    (hm : J ≤ maximalIdeal R) (hc : ∀ n : ℕ, maximalIdeal R ^ (n + c) ≤ J ^ n) :
    ∃ (t : Fin r → R) (k : ℕ), J ^ (k + 1) ≤ span (Set.range fun i => y i - t i * x) * J ^ k := by
  by_contra! hbad
  let D := r + 1 + (c + d)
  let N := D ^ d * C + 1
  have hN : 0 < N := Nat.succ_pos _
  have hlo (l : ℕ) : ↑(N ^ r * l) ≤ coheight (J ^ (r * N + l + 1)) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.mul_succ, Nat.cast_add, ← Nat.add_assoc]
      exact (add_le_add ih le_rfl).trans (grid_step x y J he hm hbad N l)
  have hhi : ↑(N ^ r * N) ≤ (↑((r * N + N + c + d) ^ d * C) : ℕ∞) :=
    (hlo N).trans ((coheight_anti (hc (r * N + N + 1))).trans
      (by rw [Nat.add_right_comm _ 1 c]; exact hg (r * N + N + c)))
  have h : N ^ r * N ≤ (r * N + N + c + d) ^ d * C := by exact_mod_cast hhi
  have hD : r * N + N + c + d ≤ N * D := by
    rw [mul_comm N, show D = r + 1 + (c + d) from rfl, add_mul, add_mul, one_mul, add_assoc]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hN) _
  apply not_lt_of_ge h
  calc
    _ ≤ (N * D) ^ d * C := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hD _)
    _ = N ^ d * (D ^ d * C) := by rw [mul_pow, mul_assoc]
    _ < N ^ d * N := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (pow_pos hN _)
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hN hdr)

private lemma shrink {J K : Ideal R} {k : ℕ} (hk : J ^ (k + 1) ≤ K * J ^ k) (n : ℕ) :
    J ^ (n + k) ≤ K ^ n * J ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add, pow_succ, pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ?_
    rw [mul_assoc, mul_assoc, ← pow_succ]
    exact mul_le_mul' le_rfl hk

/-- Over an infinite residue field, a bound of degree `d` on the colengths of powers of the
maximal ideal allows `d` of its `v` generators, after linear changes, to generate an ideal
whose `n`th power contains the `(n + c)`th power of the maximal ideal for a fixed `c`. -/
public theorem exists_reduction_of_coheight_le [IsLocalRing R] [IsNoetherianRing R]
    [Infinite (IsLocalRing.ResidueField R)] {d v C : ℕ} (hdv : d ≤ v)
    (hg : ∀ n : ℕ, coheight (maximalIdeal R ^ (n + 1)) ≤ ↑((n + d) ^ d * C))
    (x : Fin v → R) (hx : span (Set.range x) = maximalIdeal R) :
    ∃ (y : Fin d → R) (z : Fin (v - d) → R) (c : ℕ),
      span (Set.range y) ⊔ span (Set.range z) = maximalIdeal R ∧
      ∀ n : ℕ, maximalIdeal R ^ (n + c) ≤ span (Set.range y) ^ n := by
  suffices ∀ (r q : ℕ), d + r + q = v → ∀ (a : Fin (d + r) → R) (b : Fin q → R) (c : ℕ),
      span (Set.range a) ⊔ span (Set.range b) = maximalIdeal R →
      (∀ n : ℕ, maximalIdeal R ^ (n + c) ≤ span (Set.range a) ^ n) →
      ∃ (y : Fin d → R) (z : Fin (v - d) → R) (c : ℕ),
        span (Set.range y) ⊔ span (Set.range z) = maximalIdeal R ∧
        ∀ n : ℕ, maximalIdeal R ^ (n + c) ≤ span (Set.range y) ^ n by
    have h := this (v - d) 0 (by omega)
    rw [Nat.add_sub_of_le hdv] at h
    exact h x Fin.elim0 0 (by simp [hx]) (by simp [hx])
  intro r
  induction r with
  | zero =>
    intro q hq a b c h h'
    obtain rfl : q = v - d := by omega
    exact ⟨a, b, c, h, h'⟩
  | succ r ih =>
    intro q hq a b c h h'
    let J := span (Set.range a)
    have he : span {a 0} ⊔ span (Set.range (Fin.tail a)) = J := by
      rw [← Ideal.span_insert, ← Fin.range_cons, Fin.cons_self_tail]
    obtain ⟨t, k, hk⟩ := grid_eliminate (Nat.le_add_right d r) hg _ _ J he
      (le_sup_left.trans h.le) h'
    refine ih (q + 1) (by omega) (fun i => Fin.tail a i - t i * a 0) (Fin.cons (a 0) b)
      (k + c) ?_ (fun n => ?_)
    · rw [Fin.range_cons, Ideal.span_insert, sup_left_comm, ← sup_assoc, shear, he]
      exact h
    · rw [← add_assoc]
      exact (h' (n + k)).trans ((shrink hk n).trans Ideal.mul_le_left)

end Ideal
