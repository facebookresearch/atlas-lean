/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Products of two nilpotent endomorphisms

We construct two factors of the rank of the given singular map by induction on dimension.
For a square-zero map, route its independent image coordinates through a chain, or through
one spare coordinate in rank one. Otherwise compress to a hyperplane so that the dimension
and rank both drop by one. Lift factorizations of the compression by extending the upper row
and left column; a nonzero nilpotent plane compression needs a separate three-coordinate lift.
-/

open Module LinearMap
namespace NilpotentProduct
private abbrev Strong {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (T : End K V) : Prop :=
  ∃ L R : End K V, IsNilpotent L ∧ IsNilpotent R ∧ L * R = T ∧
    finrank K (range L) = finrank K (range T) ∧ finrank K (range R) = finrank K (range T)
private abbrev Bad {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (T : End K V) : Prop :=
  finrank K V = 2 ∧ finrank K (range T) = 1 ∧ IsNilpotent T
private abbrev corner {K W : Type*} [Field K] [AddCommGroup W] [Module K W] (T : End K (K × W)) :
    End K W := snd K K W ∘ₗ T ∘ₗ inr K K W
end NilpotentProduct

namespace NilpotentProduct

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

private lemma range_le_ker_of_nilpotent_of_finrank_two (hd : finrank K V = 2)
    {A : End K V} (hA : IsNilpotent A) : range A ≤ ker A := by
  obtain ⟨n, hn⟩ := hA
  have h := End.ker_pow_le_ker_pow_finrank A n
  rw [hn, ker_zero, hd] at h
  have hsq : A ^ 2 = 0 := ker_eq_top.mp (top_unique h)
  exact range_le_ker_iff.mpr (by simpa only [pow_two, End.mul_eq_comp] using hsq)

/-- A product of two nilpotents on a positive-dimensional space is neither a unit
nor a rank-one nilpotent on a plane. -/
private theorem necessity {L R T : End K V} (hpos : 0 < finrank K V)
    (hL : IsNilpotent L) (hR : IsNilpotent R) (hLR : L * R = T) :
    ¬ IsUnit T ∧ ¬ Bad T := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
  have hr : range T ≤ range L := hLR ▸ range_comp_le_range R L
  constructor
  · intro hu
    have htop : range L = ⊤ := top_unique ((isUnit_iff_range_eq_top T).mp hu ▸ hr)
    exact hL.not_isUnit ((isUnit_iff_range_eq_top L).mpr htop)
  · rintro ⟨hd, ht, hT⟩
    have hline : range T = ker T := by
      apply Submodule.eq_of_le_of_finrank_eq (range_le_ker_of_nilpotent_of_finrank_two hd hT)
      have := T.finrank_range_add_finrank_ker
      omega
    have hkill : range R ≤ ker L := calc
      range R ≤ ker R := range_le_ker_of_nilpotent_of_finrank_two hd hR
      _ ≤ ker T := hLR ▸ ker_le_ker_comp R L
      _ = range T := hline.symm
      _ ≤ range L := hr
      _ ≤ ker L := range_le_ker_of_nilpotent_of_finrank_two hd hL
    have hz : T = 0 := hLR.symm.trans (range_le_ker_iff.mp hkill)
    have hrank : finrank K (range T) = 0 := by rw [range_eq_bot.mpr hz, finrank_bot]
    exact Nat.zero_ne_one (hrank.symm.trans ht)

end NilpotentProduct

namespace NilpotentProduct

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A linear functional can avoid zero on two specified nonzero vectors, even over `𝔽₂`. -/
private lemma exists_dual_ne_zero_pair {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ g : Dual K V, g v ≠ 0 ∧ g w ≠ 0 := by
  obtain ⟨p, hp⟩ := Projective.exists_dual_ne_zero K hv
  by_cases hpw : p w = 0
  · obtain ⟨q, hq⟩ := Projective.exists_dual_ne_zero K hw
    by_cases hqv : q v = 0
    · exact ⟨p + q, by simpa [hqv] using hp, by simpa [hpw] using hq⟩
    · exact ⟨q, hqv, hq⟩
  · exact ⟨p, hp, hpw⟩

/-- Compression along `T x` drops the dimension and rank by one. In the resulting block
coordinates the lower-left column belongs to the range of the corner and the upper-right row
annihilates its kernel. No singularity hypothesis is needed. -/
private theorem exists_hyperplane_compression [FiniteDimensional K V] (T : End K V)
    (hT : T ^ 2 ≠ 0) :
    ∃ (H : Submodule K V) (e : V ≃ₗ[K] K × H),
      let S := e.conj T
      let D := corner S
      finrank K H + 1 = finrank K V ∧
        finrank K (range D) + 1 = finrank K (range T) ∧
        (S (1, 0)).2 ∈ range D ∧ ∀ w ∈ ker D, (S (0, w)).1 = 0 := by
  classical
  obtain ⟨x, hx⟩ : ∃ x : V, T (T x) ≠ 0 := by
    by_contra! hz
    apply hT
    ext v
    simpa [pow_two] using hz v
  let u := T x
  have hu : u ≠ 0 := fun h ↦ hx (by change T u = 0; simp [h])
  obtain ⟨g, hgu, hgt⟩ := exists_dual_ne_zero_pair (K := K) hu hx
  let f : Dual K V := (g (T u))⁻¹ • (g ∘ₗ T)
  have hfu : f u = 1 := inv_mul_cancel₀ hgt
  have hfx : f x ≠ 0 := mul_ne_zero (inv_ne_zero hgt) hgu
  let H := ker f
  have hle : ker T ≤ H := by
    intro v hv
    change T v = 0 at hv
    change (g (T u))⁻¹ * g (T v) = 0
    simp [hv]
  let Q : End K V := LinearMap.id - f.smulRight u
  let P : V →ₗ[K] H := Q.codRestrict H fun v ↦ by
    change f (v - f v • u) = 0
    simp [hfu]
  have hPu : P u = 0 := Subtype.ext (by change u - f u • u = 0; simp [hfu])
  let e : V ≃ₗ[K] K × H :=
    { f.prod P with
      invFun := fun z ↦ z.1 • u + (z.2 : V)
      left_inv := fun v ↦ by change f v • u + (v - f v • u) = v; abel
      right_inv := by
        rintro ⟨a, w⟩
        have hw : f w = 0 := w.property
        apply Prod.ext
        · change f (a • u + (w : V)) = a
          simp [hfu, hw]
        · apply Subtype.ext
          change a • u + (w : V) - f (a • u + (w : V)) • u = w
          simp [hfu, hw] }
  let S := e.conj T
  let D := corner S
  have hS0 (w : H) : S (0, w) = e (T (w : V)) := by
    change e (T ((0 : K) • u + (w : V))) = _
    simp
  have hS1 : S (1, 0) = e (T u) := by
    change e (T ((1 : K) • u + (0 : V))) = _
    simp
  have hD (w : H) : D w = P (T (w : V)) := congrArg Prod.snd (hS0 w)
  -- If `P (T w) = 0`, then `T w = a • u`, so `w - a • x ∈ ker T ≤ ker f`.
  -- Applying `f` gives `a = 0` since `f x ≠ 0`.
  have hk (w : H) : D w = 0 ↔ T (w : V) = 0 := by
    rw [hD]
    refine ⟨fun hw ↦ ?_, fun h ↦ by simp [h]⟩
    let a := f (T (w : V))
    have hTw : T (w : V) = a • u := sub_eq_zero.mp (congrArg Subtype.val hw)
    have hz : T ((w : V) - a • x) = 0 := by
      rw [map_sub, map_smul, hTw]; exact sub_self _
    have hfz : f ((w : V) - a • x) = 0 := hle hz
    have hwf : f w = 0 := w.property
    have ha : a * f x = 0 := by simpa [hwf] using hfz
    simp [hTw, (mul_eq_zero.mp ha).resolve_right hfx]
  have hdim : finrank K H + 1 = finrank K V := by
    simpa [Nat.add_comm] using e.symm.finrank_eq
  have hker : ker D = (ker T).comap H.subtype := Submodule.ext fun w ↦ hk w
  have hnull : finrank K (ker D) = finrank K (ker T) := by
    rw [hker]
    exact (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  refine ⟨H, e, hdim, ?_, ?_, ?_⟩
  · have h₁ := D.finrank_range_add_finrank_ker
    have h₂ := T.finrank_range_add_finrank_ker
    change finrank K (range D) + 1 = finrank K (range T)
    omega
  · -- Subtract a multiple of `x` to put `u` in `H`, without changing its image under `P ∘ T`.
    let w : H := ⟨u - (f x)⁻¹ • x, by change f (u - (f x)⁻¹ • x) = 0; simp [hfu, hfx]⟩
    refine ⟨w, ?_⟩
    change D w = (S (1, 0)).2
    rw [hD, hS1]
    change P (T (u - (f x)⁻¹ • x)) = P (T u)
    rw [map_sub, map_smul, map_sub, map_smul]
    simp [← show u = T x from rfl, hPu]
  · intro w hw
    change (S (0, w)).1 = 0
    rw [hS0, (hk w).mp hw, map_zero]
    rfl

end NilpotentProduct

namespace LinearMap

/-- In suitable coordinates, a square-zero endomorphism sends `(a, b, c)` to `(b, 0, 0)`.
The first two coordinate spaces each have dimension equal to the rank of the map. -/
private theorem exists_squareZero_split {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (T : Module.End K V) (h : T ^ 2 = 0) :
    ∃ (r s : ℕ) (e : V ≃ₗ[K] (((Fin r → K) × (Fin r → K)) × (Fin s → K))),
      r = Module.finrank K T.range ∧ 2 * r + s = Module.finrank K V ∧
        ∀ x, e (T x) = (((e x).1.2, 0), 0) := by
  classical
  have hle : T.range ≤ T.ker := LinearMap.range_le_ker_iff.mpr (by
    simpa only [pow_two, Module.End.mul_eq_comp] using h)
  let I := T.range.comap T.ker.subtype
  let j : I ≃ₗ[K] T.range := Submodule.comapSubtypeEquivOfLe hle
  obtain ⟨S, hS⟩ := I.exists_isCompl
  obtain ⟨Q, hQ⟩ := T.ker.exists_isCompl
  -- On the complement of the kernel, T is an isomorphism onto its range.
  let t : Q ≃ₗ[K] T.range := (T.ker.quotientEquivOfIsCompl Q hQ).symm.trans T.quotKerEquivRange
  have ht (q : Q) : (t q : V) = T q := rfl
  let inner := S.prodEquivOfIsCompl I hS.symm
  let g : ((S × I) × Q) ≃ₗ[K] V :=
    (inner.prodCongr (LinearEquiv.refl K Q)).trans (T.ker.prodEquivOfIsCompl Q hQ)
  have hg (z : S) (i : I) (q : Q) : T (g ((z, i), q)) = g ((0, j.symm (t q)), 0) := by
    change T (((inner (z, i) : T.ker) : V) + (q : V)) = (0 + (t q : V)) + 0
    simp only [map_add, LinearMap.mem_ker.mp (inner (z, i)).property, ht, zero_add, add_zero]
  let a := (Module.finBasis K T.range).equivFun
  let b := (Module.finBasis K S).equivFun
  let coords := (LinearEquiv.prodAssoc K S I Q).trans <|
    (LinearEquiv.prodComm K S (I × Q)).trans (((j.trans a).prodCongr (t.trans a)).prodCongr b)
  let e := g.symm.trans coords
  have he (z : S) (i : I) (q : Q) : e (g ((z, i), q)) = ((a (j i), a (t q)), b z) := by
    change coords (g.symm (g _)) = _
    rw [g.symm_apply_apply]
    rfl
  refine ⟨Module.finrank K T.range, Module.finrank K S, e, rfl, ?_, ?_⟩
  · simpa [Module.finrank_prod, Module.finrank_pi, two_mul, add_assoc] using e.finrank_eq.symm
  · intro x
    obtain ⟨⟨⟨z, i⟩, q⟩, rfl⟩ := g.surjective x
    rw [hg, he, he]
    simp

end LinearMap

namespace NilpotentProduct

variable (K : Type*) [Field K]

private abbrev C (n : ℕ) := Fin n → K
private abbrev V (r s : ℕ) := (C K r × C K r) × C K s

private def headIn (r s : ℕ) : C K r →ₗ[K] V K r s := inl K _ _ ∘ₗ inl K _ _
private def tailOut (r s : ℕ) : V K r s →ₗ[K] C K r := snd K _ _ ∘ₗ fst K _ _

/-- The canonical square-zero map `((h,t),z) ↦ ((t,0),0)`. -/
private def sqCanonical (r s : ℕ) : End K (((Fin r → K) × (Fin r → K)) × (Fin s → K)) :=
  headIn K r s ∘ₗ tailOut K r s

@[local simp] private theorem sqCanonical_apply (r s : ℕ)
    (x : ((Fin r → K) × (Fin r → K)) × (Fin s → K)) :
    sqCanonical K r s x = ((x.1.2, 0), 0) := rfl

private theorem tail_surj (r s : ℕ) : Function.Surjective (tailOut K r s) :=
  fun w => ⟨((0, w), 0), rfl⟩

private theorem head_inj (r s : ℕ) : Function.Injective (headIn K r s) :=
  fun _ _ h => congrArg (fun x : V K r s => x.1.1) h

@[local simp] private theorem finrank_range_sqCanonical (r s : ℕ) :
    finrank K (range (sqCanonical K r s)) = r := by
  rw [sqCanonical, range_comp_of_range_eq_top _ (range_eq_top.mpr (tail_surj K r s)),
    finrank_range_of_inj (head_inj K r s), finrank_fin_fun]

/-- Encode the tail into intermediate coordinates by `B` and decode by `A`. -/
private theorem strong_of_code {r s : ℕ} (A : V K r s →ₗ[K] C K r) (B : C K r →ₗ[K] V K r s)
    (hAB : Function.LeftInverse A B) (hL : IsNilpotent (headIn K r s ∘ₗ A))
    (hR : IsNilpotent (B ∘ₗ tailOut K r s)) : Strong (sqCanonical K r s) := by
  refine ⟨_, _, hL, hR, LinearMap.ext (fun x => ?_), ?_, ?_⟩
  · exact congrArg (headIn K r s) (hAB (tailOut K r s x))
  · rw [range_comp_of_range_eq_top _ (range_eq_top.mpr hAB.surjective),
      finrank_range_of_inj (head_inj K r s), finrank_fin_fun, finrank_range_sqCanonical]
  · rw [range_comp_of_range_eq_top _ (range_eq_top.mpr (tail_surj K r s)),
      finrank_range_of_inj hAB.injective, finrank_fin_fun, finrank_range_sqCanonical]

private theorem comp_pow_apply {U W : Type*} [AddCommGroup U] [Module K U]
    [AddCommGroup W] [Module K W] (b : U →ₗ[K] W) (p : W →ₗ[K] U) (k : ℕ) (x : W) :
    ((b ∘ₗ p) ^ (k + 1)) x = b (((p ∘ₗ b) ^ k) (p x)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ' _ (k + 1), pow_succ' (p ∘ₗ b) k, mul_apply_eq_comp, ih]; rfl

private def shift (m : ℕ) : End K (C K (m + 1)) :=
  LinearMap.pi (Fin.cases 0 (fun i => LinearMap.proj i.castSucc))

private theorem shift_low (m k : ℕ) (x : C K (m + 1)) (i : Fin (m + 1)) (hi : i.val < k) :
    ((shift K m ^ k) x) i = 0 := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    induction i using Fin.cases with
    | zero => rfl
    | succ j =>
      change ((shift K m ^ k) x) j.castSucc = 0
      apply ih
      change j.val + 1 < k + 1 at hi
      exact Nat.lt_of_succ_lt_succ hi

private def encode (m s : ℕ) : C K (m + 1) →ₗ[K] V K (m + 1) s :=
  let h : C K (m + 1) →ₗ[K] C K (m + 1) :=
    LinearMap.pi (Fin.cases (LinearMap.proj (Fin.last m)) (fun _ => 0))
  (h.prod (shift K m)).prod 0

private def decode (m s : ℕ) : V K (m + 1) s →ₗ[K] C K (m + 1) :=
  LinearMap.pi (Fin.lastCases (LinearMap.proj 0 ∘ₗ fst K _ _ ∘ₗ fst K _ _)
    (fun i => LinearMap.proj i.succ ∘ₗ tailOut K (m + 1) s))

private theorem decode_encode (m s : ℕ) : Function.LeftInverse (decode K m s) (encode K m s) := by
  intro w
  funext i
  induction i using Fin.lastCases with
  | last => simp [decode, encode, LinearMap.pi_apply, LinearMap.prod_apply]
  | cast i => simp [decode, encode, shift, tailOut, LinearMap.pi_apply, LinearMap.prod_apply]

private theorem large_case (n s : ℕ) : Strong (sqCanonical K (n + 2) s) := by
  apply strong_of_code K (decode K (n + 1) s) (encode K (n + 1) s) (decode_encode K _ _)
  · refine ⟨3, LinearMap.ext fun x => ?_⟩
    rw [comp_pow_apply K _ _ 2, pow_two, mul_apply_eq_comp]
    change headIn K _ s (decode K _ s (headIn K _ s (decode K _ s (headIn K _ s _)))) = 0
    rw [← map_zero (headIn K (n + 2) s)]
    apply congrArg
    funext i
    induction i using Fin.lastCases with
    | last =>
      let M := V K (n + 2) s →ₗ[K] K
      have first (a : M) (f : Fin (n + 1) → M) :
          Fin.lastCases (motive := fun _ => M) a f 0 = f 0 :=
        Fin.lastCases_castSucc (0 : Fin (n + 1))
      simp [decode, headIn, tailOut, first]
    | cast j => simp [decode, headIn, tailOut]
  · refine ⟨(n + 2) + 1, LinearMap.ext fun x => ?_⟩
    rw [comp_pow_apply]
    change encode K (n + 1) s ((shift K (n + 1) ^ (n + 2)) (tailOut K _ s x)) = 0
    rw [← map_zero (encode K (n + 1) s)]
    apply congrArg
    funext i
    exact shift_low K _ _ _ i i.isLt

private def spareIn (s : ℕ) : C K 1 →ₗ[K] V K 1 (s + 1) :=
  (0 : C K 1 →ₗ[K] C K 1 × C K 1).prod (LinearMap.pi (Fin.cases (LinearMap.proj 0) (fun _ => 0)))

private def spareOut (s : ℕ) : V K 1 (s + 1) →ₗ[K] C K 1 :=
  LinearMap.pi (fun _ => LinearMap.proj 0 ∘ₗ snd K _ _)

private theorem spare_case (s : ℕ) : Strong (sqCanonical K 1 (s + 1)) := by
  apply strong_of_code K (spareOut K s) (spareIn K s)
  · intro x
    funext i
    rw [Fin.eq_zero i]
    rfl
  · refine ⟨2, LinearMap.ext fun _ => ?_⟩
    rfl
  · refine ⟨2, LinearMap.ext fun _ => ?_⟩
    change spareIn K s 0 = 0
    exact map_zero _

/-- Outside the single two-dimensional Jordan block, the canonical square-zero map
is a product of two nilpotent maps of the same rank. -/
private theorem strong_sqCanonical (r s : ℕ) (h : ¬ (r = 1 ∧ s = 0)) :
    Strong (sqCanonical K r s) := by
  match r, s with
  | 0, s =>
    have h0 : sqCanonical K 0 s = 0 := by
      apply LinearMap.ext
      intro x
      change ((x.1.2, 0), 0) = ((0, 0), 0)
      rw [Subsingleton.elim x.1.2 0]
    rw [h0]
    exact ⟨0, 0, ⟨1, pow_one _⟩, ⟨1, pow_one _⟩, mul_zero _, rfl, rfl⟩
  | 1, 0 => exact (h ⟨rfl, rfl⟩).elim
  | 1, s + 1 => exact spare_case K s
  | n + 2, s => exact large_case K n s

end NilpotentProduct

namespace NilpotentProduct

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- Passing to the reversed composite increases the nilpotence exponent by at most one. -/
private lemma nilpotent_reverse {U : Type*} [AddCommGroup U] [Module K U]
    (f : W →ₗ[K] U) (g : U →ₗ[K] W) (h : IsNilpotent (g ∘ₗ f)) : IsNilpotent (f ∘ₗ g) := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n + 1, LinearMap.ext fun x => ?_⟩
  simp [comp_pow_apply K f g, hn]

variable [FiniteDimensional K W]

/-- Match the three entries of the border without changing the corner factors. -/
private lemma border_entries (D L R : End K W) (hLR : L * R = D)
    (hL : finrank K (range L) = finrank K (range D))
    (hR : finrank K (range R) = finrank K (range D))
    (hsing : finrank K (range D) < finrank K W)
    {b : W} (hb : b ∈ range D) (c : W →ₗ[K] K) (hc : ker D ≤ ker c) (a : K) :
    ∃ (row : W →ₗ[K] K) (col : W), row col = a ∧ L col = b ∧ ∀ w, row (R w) = c w := by
  have hker : ker R = ker D := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [← hLR]; exact ker_le_ker_comp _ _
    · have := R.finrank_range_add_finrank_ker
      have := D.finrank_range_add_finrank_ker
      omega
  have hn : ker L ≠ ⊥ := by
    intro he
    have h := L.finrank_range_add_finrank_ker
    rw [he, finrank_bot, add_zero, hL] at h
    exact hsing.ne h
  obtain ⟨t, ht, ht0⟩ := (ker L).ne_bot_iff.mp hn
  have htR : t ∉ range R := by
    rintro ⟨w, hw⟩
    have hwD : w ∈ ker D := by rw [← hLR]; exact mem_ker.mpr (hw ▸ ht : L (R w) = 0)
    exact ht0 (hw ▸ mem_ker.mp (hker ▸ hwD : w ∈ ker R))
  obtain ⟨x, hx⟩ := hb
  let col := R x + t
  have hcol : col ∉ range R := by
    intro he
    exact htR (by simpa [col] using (range R).sub_mem he (R.mem_range_self x))
  have hcolb : L col = b := by
    change L (R x + t) = b
    rw [map_add, mem_ker.mp ht, add_zero]
    exact (LinearMap.congr_fun hLR x).trans hx
  let F : range R →ₗ[K] K := ((ker R).liftQ c (hker ▸ hc)) ∘ₗ R.quotKerEquivRange.symm.toLinearMap
  obtain ⟨row, hrow, ha⟩ := F.exists_extend_of_notMem hcol a
  refine ⟨row, col, ha, hcolb, fun w => ?_⟩
  calc
    row (R w) = F ⟨R w, R.mem_range_self w⟩ := LinearMap.congr_fun hrow (R.rangeRestrict w)
    _ = c w := by
      change (ker R).liftQ c (hker ▸ hc) (R.quotKerEquivRange.symm ⟨R w, R.mem_range_self w⟩) = c w
      rw [quotKerEquivRange_symm_apply_image]; rfl

/-- Lift a strong nilpotent factorization across a one-dimensional border. -/
private theorem strong_border (S : End K (K × W)) (hD : Strong (corner S))
    (hb : (S (1, 0)).2 ∈ range (corner S))
    (hc : ∀ w ∈ ker (corner S), (S (0, w)).1 = 0)
    (hr : finrank K (range (corner S)) + 1 = finrank K (range S))
    (hsing : finrank K (range (corner S)) < finrank K W) : Strong S := by
  obtain ⟨L, R, hnL, hnR, hLR, hL, hR⟩ := hD
  let c := fst K K W ∘ₗ S ∘ₗ inr K K W
  obtain ⟨row, col, ha, hb', hc'⟩ :=
    border_entries (corner S) L R hLR hL hR hsing hb c hc (S (1, 0)).1
  let p := row.prod L
  let q := (LinearMap.toSpanSingleton K W col).coprod R
  let A := p ∘ₗ snd K K W
  let B := inr K K W ∘ₗ q
  have hnA : IsNilpotent A := nilpotent_reverse p _ hnL
  have hnB : IsNilpotent B := by
    apply nilpotent_reverse
    simpa [q] using hnR
  have hAB : A * B = S := by
    apply LinearMap.ext
    rintro ⟨a, w⟩
    have hs : a • S (1, 0) + S (0, w) = S (a, w) := by
      rw [← map_smul, ← map_add]; simp
    rw [← hs]
    change p (a • col + R w) = _
    rw [map_add, map_smul]
    exact congrArg₂ (· + ·) (congrArg (a • ·) (Prod.ext ha hb'))
      (Prod.ext (hc' w) (LinearMap.congr_fun hLR w))
  -- Both images have dimension at most one more than the corresponding corner image.
  let iL := (LinearMap.id (R := K) (M := K)).prodMap (range L).subtype
  have hAL : range A ≤ range iL := by
    rintro _ ⟨⟨a, w⟩, rfl⟩
    exact ⟨(row w, L.rangeRestrict w), rfl⟩
  let iR := inr K K W ∘ₗ (LinearMap.toSpanSingleton K W col).coprod (range R).subtype
  have hBR : range B ≤ range iR := by
    rintro _ ⟨⟨a, w⟩, rfl⟩
    exact ⟨(a, R.rangeRestrict w), rfl⟩
  have hA := (Submodule.finrank_mono hAL).trans iL.finrank_range_le
  have hB := (Submodule.finrank_mono hBR).trans iR.finrank_range_le
  rw [finrank_prod, finrank_self, hL, add_comm, hr] at hA
  rw [finrank_prod, finrank_self, hR, add_comm, hr] at hB
  refine ⟨A, B, hnA, hnB, hAB, hA.antisymm ?_, hB.antisymm ?_⟩
  · rw [← hAB]; exact Submodule.finrank_mono (range_comp_le_range _ _)
  · rw [← hAB]; change finrank K (range (A ∘ₗ B)) ≤ _
    rw [range_comp]; exact Submodule.finrank_map_le _ _

end NilpotentProduct

namespace NilpotentProduct
open Submodule
variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- Coordinates in a two-element nilpotent chain, in the order `D n, n`. -/
private lemma chainCoordinates (D : End K W) (hW : finrank K W = 2) (m n : W)
    (hm : m ≠ 0) (hn : D n = m) (hDm : D m = 0) :
    ∃ F : (K × K) ≃ₗ[K] W, ∀ y z, F (y, z) = y • m + z • n := by
  let f := (LinearMap.fst K K K).smulRight m + (LinearMap.snd K K K).smulRight n
  have hf (y z : K) : f (y, z) = y • m + z • n := rfl
  have hi : Function.Injective f := by
    rintro ⟨y,z⟩ ⟨y',z'⟩ h
    rw [hf, hf] at h
    have hzz : z = z' := smul_left_injective K hm (by simpa [hDm, hn] using congrArg D h)
    subst z'
    exact Prod.ext (smul_left_injective K hm (add_right_cancel h)) rfl
  exact ⟨f.linearEquivOfInjective hi (by simp [finrank_prod, hW]), hf⟩

/-- The exceptional border is conjugate to the three-coordinate model with nonzero `a-b*c`. -/
private theorem badBorder_coordinates (S : End K (K × W)) (hbad : Bad (corner S))
    (hb : (S (1, 0)).2 ∈ range (corner S))
    (hc : ∀ w ∈ ker (corner S), (S (0, w)).1 = 0)
    (hr : finrank K (range S) = finrank K (range (corner S)) + 1) :
    ∃ a b c : K, a - b * c ≠ 0 ∧ ∃ e : (K × W) ≃ₗ[K] K × (K × K),
      ∀ p, e (S p) = (a * (e p).1 + c * (e p).2.2, (b * (e p).1 + (e p).2.2, 0)) := by
  let D := corner S
  obtain ⟨hW, hD, k, hk⟩ := hbad
  change finrank K (range D) = 1 at hD
  change D ^ k = 0 at hk
  have hne : range D ≠ ⊥ := one_le_finrank_iff.mp hD.ge
  obtain ⟨m, ⟨n, hn⟩, hm⟩ := (range D).ne_bot_iff.mp hne
  have hDm : D m = 0 := by
    have hk' : n ∈ ker (D ^ k) := by simp [hk]
    have h2 := End.ker_pow_le_ker_pow_finrank D k hk'
    rw [hW, pow_two] at h2
    simpa only [mem_ker, mul_apply_eq_comp, hn] using h2
  obtain ⟨F, hF⟩ := chainCoordinates D hW m n hm hn hDm
  have hspan := eq_span_singleton_of_mem_of_finrank_eq_one hD (show m ∈ range D from ⟨n, hn⟩) hm
  change (S (1, 0)).2 ∈ range D at hb
  rw [hspan] at hb
  obtain ⟨b, hβ⟩ := mem_span_singleton.mp hb
  let a := (S (1, 0)).1
  let c := (S (0, n)).1
  have hA : S (1, 0) = (a, b • m) := Prod.ext rfl hβ.symm
  have hM : S (0, m) = 0 := Prod.ext (hc m hDm) hDm
  have hN : S (0, n) = (c, m) := Prod.ext rfl hn
  have hS (x y z : K) : S (x, F (y, z)) = (a * x + c * z, (b * x + z) • m) := calc
    _ = S (x • ((1, 0) : K × W) + y • ((0, m) : K × W) + z • ((0, n) : K × W)) := by
      simp [hF, Prod.smul_mk, Prod.mk_add_mk]
    _ = _ := by
      rw [map_add, map_add, map_smul, map_smul, map_smul, hA, hM, hN]
      simp [Prod.smul_mk, Prod.mk_add_mk, add_smul, smul_smul, mul_comm]
  have hdet : a - b * c ≠ 0 := by
    intro he
    have hline : range S ≤ K ∙ (c, m) := by
      rintro _ ⟨⟨x,w⟩, rfl⟩
      obtain ⟨⟨y,z⟩, rfl⟩ := F.surjective w
      rw [hS, mem_span_singleton]
      refine ⟨b * x + z, Prod.ext ?_ rfl⟩
      change (b * x + z) * c = a * x + c * z
      rw [sub_eq_zero.mp he, add_mul, mul_right_comm b x c, mul_comm z c]
    have hcm : (c, m) ≠ 0 := fun h => hm (congrArg Prod.snd h)
    have hle := Submodule.finrank_mono hline
    rw [finrank_span_singleton hcm, hr, hD] at hle
    exact (by decide : ¬ 1 + 1 ≤ 1) hle
  let E := (LinearEquiv.refl K K).prodCongr F
  have hmodel (x y z : K) : S (E (x, (y, z))) = E (a*x+c*z, (b*x+z, 0)) := by
    change S (x, F (y, z)) = (a*x+c*z, F (b*x+z, 0))
    simp [hS, hF _ 0]
  refine ⟨a, b, c, hdet, E.symm, ?_⟩
  intro p
  obtain ⟨⟨x,y,z⟩, rfl⟩ := E.surjective p
  simp only [hmodel, E.symm_apply_apply]

end NilpotentProduct

namespace NilpotentProduct

variable {K : Type*} [Field K]

/-- A shift along the basis `e + t • m, m, n`, in the original coordinates. -/
private def leftShift (t : K) : End K (K × (K × K)) :=
  let x := fst K K (K × K)
  let y := fst K K K ∘ₗ snd K K (K × K)
  let z := snd K K K ∘ₗ snd K K (K × K)
  let f := y - t • x
  f.prod ((t • f + z).prod 0)

/-- The right factor, whose first and third coordinates are proportional. -/
private def rightFactor (a c p q t h : K) : End K (K × (K × K)) :=
  let x := fst K K (K × K)
  let z := snd K K K ∘ₗ snd K K (K × K)
  let u := a • x + c • z
  let v := p • x + q • z
  (h • v).prod ((t • (h • v) + u).prod v)

/-- If the two nonzero columns are independent, this three-dimensional coordinate map
is a product of nilpotents, each of the same rank as the map. -/
private theorem strong_three_of_det_ne_zero (S : End K (K × (K × K))) (a b c d : K)
    (hdet : a * d - b * c ≠ 0)
    (hS : ∀ x y z, S (x, y, z) = (a * x + c * z, b * x + d * z, 0)) : Strong S := by
  -- In the basis `e + t • m, m, n`, the second row becomes `(b - t*a, 0, d - t*c)`.
  obtain ⟨t, ht⟩ : ∃ t : K, b - t * a ≠ 0 := by
    by_cases hb : b = 0
    · refine ⟨1, ?_⟩
      have ha : a ≠ 0 := by
        rintro rfl
        simp [hb] at hdet
      simpa [hb] using ha
    · exact ⟨0, by simpa using hb⟩
  let p := b - t * a
  let q := d - t * c
  let h := -q / p
  have hpq : p * h + q = 0 := by
    change p * (-q / p) + q = 0
    field_simp [show p ≠ 0 from ht]
    ring
  let L := leftShift t
  let R := rightFactor a c p q t h
  have hL (x y z : K) : L (x, y, z) = (y - t * x, t * (y - t * x) + z, 0) := rfl
  have hR (x y z : K) : R (x, y, z) =
      (h * (p * x + q * z), t * (h * (p * x + q * z)) + (a * x + c * z), p * x + q * z) := rfl
  have hLR : L * R = S := by
    apply LinearMap.ext
    rintro ⟨x, y, z⟩
    rw [mul_apply_eq_comp, hR, hL, hS]
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> dsimp [p, q] <;> ring
  refine ⟨L, R, ⟨3, ?_⟩, ⟨3, ?_⟩, hLR, ?_, ?_⟩
  · apply LinearMap.ext
    rintro ⟨x, y, z⟩
    simp only [pow_succ, pow_zero, mul_apply_eq_comp, one_apply_eq_self, hL]
    change (_, _, (0 : K)) = (0, 0, 0)
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> dsimp only <;> ring
  · -- On applying R twice, both the first and third coordinates vanish.
    have hv (v : K) : p * (h * v) + q * v = 0 := by linear_combination v * hpq
    apply LinearMap.ext
    rintro ⟨x, y, z⟩
    simp only [pow_succ, pow_zero, mul_apply_eq_comp, one_apply_eq_self, hR, hv, mul_zero, add_zero]
    rfl
  · -- The left factor and S both have the entire `z = 0` plane as their image.
    have hr : range L = range S := by
      apply le_antisymm _ (hLR ▸ LinearMap.range_comp_le_range R L)
      rintro _ ⟨⟨x, y, z⟩, rfl⟩
      rw [hL]
      generalize y - t * x = u
      generalize t * u + z = v
      refine ⟨((d * u - c * v) / (a * d - b * c), 0, (a * v - b * u) / (a * d - b * c)), ?_⟩
      rw [hS]
      refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> dsimp only <;>
        rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hdet] <;> ring
    rw [hr]
  · -- The right factor and S both kill exactly the same vectors.
    have hk : ker R = ker S := by
      apply le_antisymm (hLR ▸ LinearMap.ker_le_ker_comp R L)
      rintro ⟨x, y, z⟩ hv
      have hzero := LinearMap.mem_ker.mp hv
      rw [hS] at hzero
      obtain ⟨hu, hw⟩ : a * x + c * z = 0 ∧ b * x + d * z = 0 :=
        ⟨congrArg Prod.fst hzero, congrArg (fun v : K × (K × K) => v.2.1) hzero⟩
      have hv' : p * x + q * z = 0 := by
        dsimp [p, q]
        linear_combination hw - t * hu
      rw [LinearMap.mem_ker, hR, hv', hu]
      simp
    apply Nat.add_right_cancel (m := finrank K (ker S))
    calc
      _ = finrank K (K × (K × K)) := hk ▸ R.finrank_range_add_finrank_ker
      _ = _ := S.finrank_range_add_finrank_ker.symm

/-- The `d = 1` coordinate form of `strong_three_of_det_ne_zero`. -/
private theorem strong_three (S : End K (K × (K × K))) (a b c : K) (hdet : a - b * c ≠ 0)
    (hS : ∀ x y z, S (x, y, z) = (a * x + c * z, b * x + z, 0)) : Strong S := by
  apply strong_three_of_det_ne_zero S a b c 1 (by simpa using hdet)
  simpa using hS

end NilpotentProduct

namespace NilpotentProduct
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

private theorem finrank_range_conj (e : V ≃ₗ[K] W) (T : End K V) :
    finrank K (range (e.conj T)) = finrank K (range T) := by
  change finrank K (range ((e.toLinearMap ∘ₗ T) ∘ₗ e.symm.toLinearMap)) = _
  rw [LinearEquiv.range_comp, LinearMap.range_comp, LinearEquiv.finrank_map_eq]

private theorem strong_pull (e : V ≃ₗ[K] W) {T : End K V} {S : End K W}
    (comm : ∀ x, e (T x) = S (e x)) (h : Strong S) : Strong T := by
  obtain ⟨L, R, hL, hR, hprod, hl, hr⟩ := h
  let g := e.symm.conjRingEquiv
  have hg : g S = T := LinearMap.ext fun x => by
    change e.symm (S (e x)) = T x
    rw [← comm, e.symm_apply_apply]
  refine ⟨g L, g R, hL.map g, hR.map g, ?_, ?_, ?_⟩
  · rw [← map_mul, hprod, hg]
  · rw [← hg]
    exact (finrank_range_conj e.symm L).trans (hl.trans (finrank_range_conj e.symm S).symm)
  · rw [← hg]
    exact (finrank_range_conj e.symm R).trans (hr.trans (finrank_range_conj e.symm S).symm)

end NilpotentProduct

namespace NilpotentProduct

private theorem square_zero_case {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (T : End K V) (hsq : T ^ 2 = 0) (hnb : ¬ Bad T) : Strong T := by
  obtain ⟨r, s, e, hr, hdim, he⟩ := LinearMap.exists_squareZero_split T hsq
  have h : ¬ (r = 1 ∧ s = 0) := by
    rintro ⟨rfl, rfl⟩
    exact hnb ⟨by omega, hr.symm, ⟨2, hsq⟩⟩
  exact strong_pull e (S := sqCanonical K r s) he (strong_sqCanonical K r s h)

private theorem exceptional_case {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (S : End K (K × W)) (hbad : Bad (corner S))
    (hb : (S (1, 0)).2 ∈ range (corner S)) (hc : ∀ w ∈ ker (corner S), (S (0, w)).1 = 0)
    (hr : finrank K (range (corner S)) + 1 = finrank K (range S)) : Strong S := by
  obtain ⟨a, b, c, hdet, e, he⟩ := badBorder_coordinates S hbad hb hc hr.symm
  let J := e.conj S
  apply strong_pull e (S := J)
  · intro x
    change e (S x) = e (S (e.symm (e x)))
    rw [e.symm_apply_apply]
  · apply strong_three J a b c hdet
    intro x y z
    change e (S (e.symm (x, y, z))) = _
    simpa only [e.apply_symm_apply] using he (e.symm (x, y, z))

end NilpotentProduct

namespace NilpotentProduct
universe u v

/-- Rank-preserving factorization by induction on the dimension. The square-zero case is
explicit; otherwise compress to a hyperplane, treating the one forbidden corner separately. -/
private theorem build_factors {K : Type u} [Field K] (n : ℕ) :
    ∀ {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V] (T : End K V),
      finrank K V = n → finrank K (range T) < finrank K V → ¬ Bad T → Strong T := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ _ T hd hsing hnb
    by_cases hsq : T ^ 2 = 0
    · exact square_zero_case T hsq hnb
    obtain ⟨H, e, hdim, hrank, hcol, hrow⟩ := exists_hyperplane_compression T hsq
    let S := e.conj T
    let D := corner S
    have hrank : finrank K (range D) + 1 = finrank K (range T) := hrank
    have hrankS : finrank K (range D) + 1 = finrank K (range S) :=
      hrank.trans (finrank_range_conj e T).symm
    have hless : finrank K (range D) < finrank K H := by omega
    apply strong_pull e (S := S)
    · intro x
      change e (T x) = e (T (e.symm (e x)))
      rw [e.symm_apply_apply]
    by_cases hbad : Bad D
    · exact exceptional_case S hbad hcol hrow hrankS
    · have hrec := ih (finrank K H) (by omega) D rfl hless hbad
      exact strong_border S hrec hcol hrow hrankS hless

end NilpotentProduct

namespace Module.End
open NilpotentProduct
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- **Nilpotent factors of the rank of a singular operator.**
Let $T$ be singular on a finite-dimensional vector space over a field. Unless the space has
dimension two and $T$ is nilpotent of rank one, there exist nilpotent endomorphisms $L,R$
over the same field with $LR=T$ and with both factors of rank $\operatorname{rank} T$.

Source: C. Hattingh, *A note on Products of Nilpotent Matrices*, preprint,
[arXiv:1608.04666v3, §3.2, Theorem 4, p. 7](https://arxiv.org/pdf/1608.04666v3#page=7),
states the all-field existence criterion, attributing it to Sourour and Laffey. The equal-rank
refinement is stated, for complex matrices, in D. Kokol Bukovšek, T. Košir, N. Novak and
P. Oblak, *Products of commuting nilpotent operators*, Electron. J. Linear Algebra 16 (2007),
§1, p. 237, which attributes it to Laffey and Sourour. -/
public theorem exists_mul_nilpotents_of_singular (T : End K V) (hs : ¬ IsUnit T)
    (hex : ¬ (finrank K V = 2 ∧ finrank K (range T) = 1 ∧ IsNilpotent T)) :
    ∃ L R : End K V, IsNilpotent L ∧ IsNilpotent R ∧ L * R = T ∧
      finrank K (range L) = finrank K (range T) ∧ finrank K (range R) = finrank K (range T) := by
  exact build_factors (finrank K V) T rfl
    (Submodule.finrank_lt fun h => hs (T.isUnit_iff_range_eq_top.mpr h)) hex

/-- **Products of two nilpotent endomorphisms.**
Let $T$ be an endomorphism of a nonzero finite-dimensional vector space over any field. Then
$T$ is the product of two nilpotent endomorphisms if and only if it is singular and is not a
rank-one nilpotent on a two-dimensional space. The factors are not required to commute.

Source: C. Hattingh, *A note on Products of Nilpotent Matrices*, preprint,
[arXiv:1608.04666v3, §3.2, Theorem 4, p. 7](https://arxiv.org/pdf/1608.04666v3#page=7),
for the matrix statement over an arbitrary field. Hattingh attributes the all-field result to
Sourour and Laffey independently. Hattingh states the exception as a nonzero nilpotent
$2\times2$ matrix; here it is stated as a nilpotent of rank one on a two-dimensional space. -/
public theorem exists_mul_nilpotents_iff [Nontrivial V] (T : End K V) :
    (∃ L R : End K V, IsNilpotent L ∧ IsNilpotent R ∧ L * R = T) ↔
      ¬ IsUnit T ∧ ¬ (finrank K V = 2 ∧ finrank K (range T) = 1 ∧ IsNilpotent T) := by
  constructor
  · rintro ⟨L, R, hL, hR, hp⟩
    exact necessity (Module.finrank_pos (R := K)) hL hR hp
  · rintro ⟨hs, hex⟩
    obtain ⟨L, R, hL, hR, hp, _, _⟩ := T.exists_mul_nilpotents_of_singular hs hex
    exact ⟨L, R, hL, hR, hp⟩

end Module.End
