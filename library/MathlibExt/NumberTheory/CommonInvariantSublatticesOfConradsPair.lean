/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.Set.Card
import MathlibExt.NumberTheory.JacobiTwoSquareCount
import MathlibExt.NumberTheory.GaussianResidueCardinality
import Mathlib.Tactic

/-! # Sublattices invariant under a pair of commuting integral matrices -/

namespace MetaMathlibExt
open Matrix AddSubgroup Finset
private abbrev G :=
  GaussianInt

private abbrev W :=
  Fin 3 → ℤ

private abbrev Iu : G :=
  ⟨0, 1⟩

private abbrev A : Matrix (Fin 3) (Fin 3) ℤ :=
  !![7, -10, 5; 4, -5, 3; -1, 3, 0]

private abbrev B : Matrix (Fin 3) (Fin 3) ℤ :=
  !![8, -11, 6; 5, -6, 4; 0, 2, 1]

private def split : W ≃+ ℤ × G
    where
  toFun x := (x 0 - x 1 + x 2, ⟨-2 * x 0 + 3 * x 1 - x 2, x 0 - 2 * x 1 + x 2⟩)
  invFun x := ![x.1 - x.2.re - 2 * x.2.im, x.1 - x.2.im, x.1 + x.2.re + x.2.im]
  left_inv x := by ext i; fin_cases i <;> simp <;> ring
  right_inv := by
    rintro ⟨t, ⟨a, b⟩⟩; apply Prod.ext
    · simp; ring
    · apply Zsqrtd.ext <;> simp <;> ring
  map_add' x y := by
    apply Prod.ext
    · simp; ring
    · apply Zsqrtd.ext <;> simp <;> ring

private lemma splitActs (v : W) :
    split (A *ᵥ v) = (2 * (split v).1, Iu * (split v).2) ∧
      split (B *ᵥ v) = (3 * (split v).1, Iu * (split v).2) := by
  constructor <;> apply Prod.ext <;>
    first
    |
      (apply Zsqrtd.ext <;>
            simp [split, A, B, Iu, dotProduct, Fin.sum_univ_three,
              Zsqrtd.re_mul, Zsqrtd.im_mul] <;>
          ring)
    | (simp [split, A, B, dotProduct, Fin.sum_univ_three]; ring)

private abbrev stable (L : AddSubgroup W) :=
  ∀ v ∈ L, A *ᵥ v ∈ L ∧ B *ᵥ v ∈ L

private def lat (d : ℕ) (J : Ideal G) :=
  ((zmultiples (d : ℤ)).prod J.toAddSubgroup).comap split.toAddMonoidHom

private lemma prodMap (d : ℕ) (J : Ideal G) :
    (lat d J).map split.toAddMonoidHom = (zmultiples (d : ℤ)).prod J.toAddSubgroup :=
  map_comap_eq_self_of_surjective split.surjective _

private lemma indexLat (d : ℕ) (J : Ideal G) : (lat d J).index = d * Nat.card (G ⧸ J) := by
  rw [← AddSubgroup.index_map_equiv (lat d J) split];
  change ((lat d J).map split.toAddMonoidHom).index = _;
  rw [prodMap, index_prod, Int.index_zmultiples, Int.natAbs_natCast]; rfl

private lemma stableLat (d : ℕ) (J : Ideal G) : stable (lat d J) := by
  intro v H; change (split v).1 ∈ zmultiples (d : ℤ) ∧ (split v).2 ∈ J at H
  constructor <;> change (_ ∈ zmultiples (d : ℤ)) ∧ (_ ∈ J)
  · change (split (A *ᵥ v)).1 ∈ _ ∧ (split (A *ᵥ v)).2 ∈ _; rw [(splitActs v).1];
    exact ⟨(zmultiples (d : ℤ)).zsmul_mem H.1 2, J.mul_mem_left _ H.2⟩
  · change (split (B *ᵥ v)).1 ∈ _ ∧ (split (B *ᵥ v)).2 ∈ _; rw [(splitActs v).2];
    exact ⟨(zmultiples (d : ℤ)).zsmul_mem H.1 3, J.mul_mem_left _ H.2⟩

private lemma classify {L : AddSubgroup W} (H : stable L) : ∃ d J, L = lat d J := by
  let S := L.map split.toAddMonoidHom
  have act (t : ℤ) (z : G) (Y : (t, z) ∈ S) : (2 * t, Iu * z) ∈ S ∧ (3 * t, Iu * z) ∈ S := by
    obtain ⟨v, V, E⟩ := Y; change split v = (t, z) at E; obtain ⟨a, b⟩ := H v V;
    have T := splitActs v; rw [E] at T; exact ⟨⟨_, a, T.1⟩, ⟨_, b, T.2⟩⟩
  have proj (t : ℤ) (z : G) (Y : (t, z) ∈ S) : (t, (0 : G)) ∈ S := by
    obtain ⟨a, b⟩ := act t z Y; have E := S.sub_mem b a;
    change (3 * t - 2 * t, Iu * z - Iu * z) ∈ S at E;
    simpa only [show 3 * t - 2 * t = t by ring, sub_self] using E
  let T : AddSubgroup ℤ := S.comap (AddMonoidHom.inl ℤ G)
  let C : AddSubgroup G := S.comap (AddMonoidHom.inr ℤ G)
  have im (x : G) (X : x ∈ C) : Iu * x ∈ C := (act 0 x X).1
  have closed (r x : G) (X : x ∈ C) : r * x ∈ C := by
    have Y := C.add_mem (C.zsmul_mem X r.re) (C.zsmul_mem (im x X) r.im)
    convert Y using 1; rw [zsmul_eq_mul, zsmul_eq_mul];
    apply Zsqrtd.ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul, Iu]
  let J : Ideal G := { C with smul_mem' := fun r _ hx ↦ closed r _ hx }
  obtain ⟨t, E⟩ := T.isAddCyclic_iff_exists_zmultiples_eq.mp T.isAddCyclic
  have T' : zmultiples (t.natAbs : ℤ) = T := by
    rw [← E]; ext a;
    simp only [Int.mem_zmultiples_iff, Int.natCast_natAbs, abs_dvd]
  use t.natAbs, J; ext v;
  have M := AddSubgroup.mem_map_equiv (f := split) (K := L) (x := split v);
  rw [split.symm_apply_apply] at M
  rw [← M]; change split v ∈ S ↔ (split v).1 ∈ zmultiples _ ∧ (split v).2 ∈ J; rw [T'];
  generalize split v = x; rcases x with ⟨t, z⟩
  constructor
  · intro V; have pr := proj t z V; refine ⟨pr, ?_⟩; change ((0 : ℤ), z) ∈ S;
    simpa using S.sub_mem V pr
  · rintro ⟨a, b⟩;
    exact
      (by simpa using S.add_mem (show (t, (0 : G)) ∈ S from a) (show ((0 : ℤ), z) ∈ S from b))

private lemma uniqueLat {d e : ℕ} {I J : Ideal G} (H : lat d I = lat e J) : d = e ∧ I = J := by
  have M := congrArg (AddSubgroup.map split.toAddMonoidHom) H; rw [prodMap, prodMap] at M
  have a : zmultiples (d : ℤ) = zmultiples (e : ℤ) := by
    ext t;
    simpa only [AddSubgroup.mem_prod, AddSubgroup.zero_mem, and_true] using
      (SetLike.ext_iff.mp M (t, 0))
  have b : I = J := by
    apply SetLike.ext; intro z;
    change z ∈ I.toAddSubgroup ↔ z ∈ J.toAddSubgroup;
    simpa only [AddSubgroup.mem_prod, AddSubgroup.zero_mem, true_and] using
      (SetLike.ext_iff.mp M (0, z))
  have i := congrArg AddSubgroup.index a;
  rw [Int.index_zmultiples, Int.index_zmultiples, Int.natAbs_natCast, Int.natAbs_natCast] at i;
  exact ⟨i, b⟩

private abbrev normF (n : ℕ) :=
  { x : G // x.norm.natAbs = n }

private abbrev ideals (n : ℕ) :=
  { I : Ideal G // Nat.card (G ⧸ I) = n }

private lemma normIndex (z : G) : Nat.card (G ⧸ Ideal.span { z }) = z.norm.natAbs := by
  simp only [GaussianInt.card_quotient_span, GaussianInt.natAbs_norm_eq, pow_two]

private lemma idealCount (n : ℕ) (N : 0 < n) :
    (Nat.card (ideals n) : ℤ) = SumSquares.divChiSum n := by
  classical
  let g (I : ideals n) := Submodule.IsPrincipal.generator I.val
  have gen (I : ideals n) : Ideal.span {g I} = I.val := Ideal.span_singleton_generator _
  have norm (I : ideals n) : (g I).norm.natAbs = n :=
    (normIndex _).symm.trans
      ((congrArg (fun I : Ideal G ↦ Nat.card (G ⧸ I)) (gen I)).trans I.property)
  have nz (I : ideals n) : g I ≠ 0 := by
    intro h; have A := norm I; rw [h] at A;
    change 0 = n at A; omega
  let u := GaussianInt.unitVal
  have un (j : Fin 4) : IsUnit (u j) :=
    IsUnit.of_mul_eq_one (GaussianInt.unitValInv j) (GaussianInt.unitVal_mul_unitValInv j)
  have span (I : ideals n) (i : Fin 4) : Ideal.span {g I * u i} = I.val := by
    rw [← gen I];
    apply Ideal.span_singleton_eq_span_singleton.mpr; apply Associated.symm;
    exact ⟨(un i).unit, by rw [IsUnit.unit_spec]⟩
  let f (x : ideals n × Fin 4) : normF n :=
    ⟨g x.1 * u x.2, by
      rw [Zsqrtd.norm_mul, Int.natAbs_mul, norm, Zsqrtd.norm_eq_one_iff.mpr (un _), mul_one]⟩
  have inj : Function.Injective f := by
    rintro ⟨I, i⟩ ⟨J, j⟩ H;
    have E := congrArg Subtype.val H; change g I * u i = g J * u j at E;
    obtain rfl : I = J :=
      Subtype.ext
        ((span I i).symm.trans
          ((congrArg (fun z : G ↦ Ideal.span { z }) E).trans (span J j)));
    exact Prod.ext rfl (GaussianInt.unitVal_inj (mul_left_cancel₀ (nz _) E))
  have onto : Function.Surjective f := by
    rintro ⟨z, Z⟩; let I : ideals n := ⟨Ideal.span { z }, (normIndex z).trans Z⟩;
    have E : Ideal.span {g I} = Ideal.span { z } := gen I
    obtain ⟨v, V⟩ := Ideal.span_singleton_eq_span_singleton.mp E;
    obtain ⟨i, T⟩ := GaussianInt.unitVal_complete v v.isUnit;
    exact ⟨(I, i), Subtype.ext (by change g I * u i = z; rw [show u i = v from T, V])⟩
  let e := Equiv.ofBijective f ⟨inj, onto⟩;
  let finite : Finite (ideals n) :=
    Finite.of_injective (fun I ↦ f (I, 0)) (fun _ _ h ↦ congrArg Prod.fst (inj h))
  have C := Nat.card_congr e; rw [Nat.card_prod, Nat.card_fin] at C
  have R := SumSquares.representationNumber_two_jacobi_count n N;
  rw [SumSquares.representationNumber_two_eq,
    Fintype.card_congr (SumSquares.pairEquivGaussianNormFiber n), ← Nat.card_eq_fintype_card,
    ← C] at R;
  push_cast at R; change _ = SumSquares.divChiSum n; dsimp [SumSquares.divChiSum]; linarith

private lemma finiteIdeals (n : ℕ) : Finite (ideals n) := by
  classical
  let gen (I : ideals n) := Submodule.IsPrincipal.generator I.val
  let f (I : ideals n) : normF n :=
    ⟨gen I, by rw [← normIndex, Ideal.span_singleton_generator]; exact I.property⟩
  apply Finite.of_injective f; intro I J H; apply Subtype.ext;
  have E := congrArg (fun u : normF n ↦ Ideal.span { u.val }) H;
  change Ideal.span {gen I} = Ideal.span {gen J} at E;
  simpa only [gen, Ideal.span_singleton_generator] using E

private abbrev family (n : ℕ) :=
  { L : AddSubgroup W // stable L ∧ L.index = n }

private lemma number (n : ℕ) (N : n ≠ 0) :
    (Nat.card (family n) : ℤ) = ∑ j ∈ n.divisors, SumSquares.divChiSum j := by
  classical
  let F := (j : n.divisors) × ideals j.val
  let f (v : F) : family n :=
    ⟨lat (n / v.1.val) v.2.val, stableLat (n / v.1.val) v.2.val, by
      rw [indexLat, v.2.property, Nat.div_mul_cancel (Nat.mem_divisors.mp v.1.property).1]⟩
  have inj : Function.Injective f := by
    rintro ⟨i, I⟩ ⟨j, J⟩ h;
    obtain ⟨_, E⟩ := uniqueLat (congrArg Subtype.val h);
    have ij : i.val = j.val := I.property.symm.trans (E ▸ J.property);
    obtain rfl := Subtype.ext ij; congr 1; exact Subtype.ext E
  have sur : Function.Surjective f := by
    rintro ⟨L, H, C⟩; obtain ⟨d, J, rfl⟩ := classify H; rw [indexLat] at C;
    let j := Nat.card (G ⧸ J); change d * j = n at C
    have jpos : 0 < j := by
      by_contra! h; have Z : j = 0 := by omega
      rw [Z, mul_zero] at C; exact N C.symm
    have div : j ∣ n := ⟨d, C.symm.trans (mul_comm ..)⟩
    refine ⟨⟨⟨j, Nat.mem_divisors.mpr ⟨div, N⟩⟩, ⟨J, rfl⟩⟩, Subtype.ext ?_⟩;
    change lat (n / j) J = lat d J; rw [← C, Nat.mul_div_cancel _ jpos]
  let fin (j : n.divisors) : Finite (ideals j.val) := finiteIdeals _
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨inj, sur⟩), Nat.card_sigma, Nat.cast_sum];
  rw [← sum_attach n.divisors SumSquares.divChiSum, Finset.univ_eq_attach]
  apply sum_congr rfl; intro j _;
  exact
    idealCount _
      (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp j.property).1 (Nat.pos_of_ne_zero N))

private lemma mult (m n : ℕ) (M : 0 < m) (N : 0 < n) (C : m.Coprime n) :
    Nat.card (family (m * n)) = Nat.card (family m) * Nat.card (family n) := by
  apply Nat.cast_injective (R := ℤ);
  rw [Nat.cast_mul, number _ (Nat.mul_pos M N).ne', number _ M.ne', number _ N.ne']
  have E : (m * n).divisors = (m.divisors ×ˢ n.divisors).image (fun z : ℕ × ℕ ↦ z.1 * z.2) :=
    by rw [Nat.divisors_mul]; exact Finset.mul_def
  rw [E, Finset.sum_image C.mul_injOn_divisors, Finset.sum_product, Finset.sum_mul_sum];
  apply sum_congr rfl; intro i I; apply sum_congr rfl; intro j J;
  apply SumSquares.divChiSum_mul_of_coprime;
  exact
    C.coprime_dvd_left (Nat.mem_divisors.mp I).1 |>.coprime_dvd_right
      (Nat.mem_divisors.mp J).1

private lemma localNumber {p : ℕ} (P : Nat.Prime p) (e : ℕ) :
    Nat.card (family (p ^ e)) =
      if p = 2 then e + 1 else if p % 4 = 1 then (e + 1) * (e + 2) / 2 else e / 2 + 1 := by
  have H := number (p ^ e) (pow_ne_zero _ P.ne_zero); rw [Nat.sum_divisors_prime_pow P] at H
  by_cases two : p = 2
  · subst p;
    simp only [ite_true, SumSquares.divChiSum_prime_pow_two, sum_const, card_range,
      nsmul_eq_mul, mul_one] at H ⊢;
    exact_mod_cast H
  · rw [ite_eq_right two]; by_cases s : p % 4 = 1
    · rw [ite_eq_left s]; simp_rw [SumSquares.divChiSum_prime_pow_split P s] at H
      have eq (j : ℕ) : 2 * (∑ i ∈ range (j + 1), (i + 1)) = (j + 1) * (j + 2) := by
        induction j with
        | zero => decide
        | succ j ih => rw [sum_range_succ, Nat.mul_add, ih]; ring
      have Z : Nat.card (family (p ^ e)) = ∑ i ∈ range (e + 1), (i + 1) := by exact_mod_cast H
      rw [Z]; have V := eq e; omega
    · rw [ite_eq_right s];
      have r : p % 4 = 3 := by have O := P.odd_of_ne_two two; rw [Nat.odd_iff] at O; omega
      simp_rw [SumSquares.divChiSum_prime_pow_inert P r] at H
      have E (j : ℕ) :
        (∑ i ∈ range (j + 1), if Even i then (1 : ℤ) else 0) = ((j / 2 + 1 : ℕ) : ℤ) := by
        induction j with
        | zero => decide
        | succ j ih =>
          rw [sum_range_succ, ih]
          by_cases h : Even (j + 1) <;> simp [h] <;> rw [Nat.even_iff] at h <;> omega
      exact_mod_cast H.trans (E e)

/-- **Common invariant sublattices of a commuting integral pair.**
Let $A=\begin{pmatrix}7&-10&5\\4&-5&3\\-1&3&0\end{pmatrix}$ and
$B=\begin{pmatrix}8&-11&6\\5&-6&4\\0&2&1\end{pmatrix}$, which commute. An integral change of
coordinates identifies $\mathbb Z^3$ with $\mathbb Z\oplus\mathbb Z[i]$. The two matrices then act
by $(2,i)$ and $(3,i)$; their difference $B-A$ projects onto the integer line. Every common stable
sublattice is uniquely $dℤ⊕J$ for a nonnegative integer $d$ and a Gaussian ideal $J$. Its index is
$d$ times the size of the Gaussian residue ring, with infinite index recorded as zero. For positive
indices the count is multiplicative. For a prime $p$ and a natural number $e$, the count at index
$p^e$ is $e+1$ for $p=2$, $(e+1)(e+2)/2$ for $p≡1$ modulo four, and $⌊e/2⌋+1$ otherwise.

Source: K. Conrad, [*Simultaneous Commutativity of Operators*](https://kconrad.math.uconn.edu/blurbs/linmultialg/simulcomm.pdf),
Example 2, p. 1, for the pair and its simultaneous complex eigenbasis. The integral
splitting, stable lattices and counts are derived here. -/
public theorem common_invariant_sublattices_of_conrads_commuting_integral_pair :
    let A : Matrix (Fin 3) (Fin 3) ℤ := !![7, -10, 5; 4, -5, 3; -1, 3, 0]
    let B : Matrix (Fin 3) (Fin 3) ℤ := !![8, -11, 6; 5, -6, 4; 0, 2, 1]
    let V := Fin 3 → ℤ;
    let i : GaussianInt := ⟨0, 1⟩
    let stable (L : AddSubgroup V) := ∀ x ∈ L, A *ᵥ x ∈ L ∧ B *ᵥ x ∈ L
    let f (n : ℕ) := Nat.card { L : AddSubgroup V // stable L ∧ L.index = n }
    ∃ e : V ≃+ ℤ × GaussianInt,
      (∀ x, e x = (x 0 - x 1 + x 2, ⟨-2 * x 0 + 3 * x 1 - x 2, x 0 - 2 * x 1 + x 2⟩)) ∧
        (∀ x,
            e (A *ᵥ x) = (2 * (e x).1, i * (e x).2) ∧
              e (B *ᵥ x) = (3 * (e x).1, i * (e x).2)) ∧
          (∀ L : AddSubgroup V,
              stable L ↔
                ∃! p : ℕ × Ideal GaussianInt,
                  L =
                    ((AddSubgroup.zmultiples (p.1 : ℤ)).prod p.2.toAddSubgroup).comap
                      e.toAddMonoidHom) ∧
            (∀ (d : ℕ) (J : Ideal GaussianInt),
                (((AddSubgroup.zmultiples (d : ℤ)).prod J.toAddSubgroup).comap
                      e.toAddMonoidHom).index =
                  d * Nat.card (GaussianInt ⧸ J)) ∧
              (∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → f (m * n) = f m * f n) ∧
                ∀ p e : ℕ,
                  p.Prime →
                    f (p ^ e) =
                      if p = 2 then e + 1
                      else if p % 4 = 1 then (e + 1) * (e + 2) / 2 else e / 2 + 1 := by
  intro A B V i st f;
  refine ⟨split, fun _ ↦ rfl, splitActs, ?_, indexLat, mult, fun _ e P ↦ localNumber P e⟩
  intro L; constructor
  · intro H; obtain ⟨d, J, E⟩ := classify H; refine ⟨(d, J), E, ?_⟩; rintro ⟨g, I⟩ G;
    exact Prod.ext (uniqueLat (G.symm.trans E)).1 (uniqueLat (G.symm.trans E)).2
  · rintro ⟨⟨d, J⟩, E, _⟩; exact E ▸ stableLat d J

end MetaMathlibExt
