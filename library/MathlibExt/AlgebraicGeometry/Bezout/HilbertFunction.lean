/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Bezout.Basic

/-!
# Hilbert function of a homogeneous regular sequence

Let `S = K[X_0, …, X_n]` and let `f_1, …, f_n` be forms of degrees `d_1, …, d_n` forming a
weakly regular sequence in `S`. We show that the Hilbert function of `S / (f_1, …, f_n)` is
eventually equal to `d_1 ⋯ d_n`.
-/

@[expose] public section

open MvPolynomial RingTheory.Sequence IsLocalRing

attribute [local instance] MvPolynomial.gradedAlgebra

namespace MathlibExt.AlgebraicGeometry.Bezout

namespace HilbertFunction

variable {K σ : Type*} [Field K]

/-- The forms of degree `t` lying in `I`, as a subspace of the space of forms of degree `t`. -/
private noncomputable abbrev degPart (I : Ideal (MvPolynomial σ K)) (t : ℕ) :
    Submodule K (homogeneousSubmodule σ K t) :=
  Submodule.comap (homogeneousSubmodule σ K t).subtype (I.restrictScalars K)

/-- Membership in the degree-`t` part of `I`. -/
private theorem mem_degPart {I : Ideal (MvPolynomial σ K)} {t : ℕ}
    {x : homogeneousSubmodule σ K t} :
    x ∈ degPart I t ↔ (x : MvPolynomial σ K) ∈ I := Iff.rfl

/-- The Hilbert function is the codimension of the degree-`t` part of `I`. -/
private theorem hilbertFn_eq_finrank (I : Ideal (MvPolynomial σ K)) (t : ℕ) :
    hilbertFn I t = Module.finrank K (homogeneousSubmodule σ K t ⧸ degPart I t) := rfl

/-- The forms of a fixed degree in finitely many variables form a finite-dimensional space. -/
private theorem finite_homogeneousSubmodule [Finite σ] (t : ℕ) :
    Module.Finite K (homogeneousSubmodule σ K t) :=
  Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg σ K t)

attribute [local instance] finite_homogeneousSubmodule

/-- The number of monomials of degree `t` in `N + 1` variables is `binom(N + t, N)`. -/
private theorem finrank_homogeneousSubmodule (N t : ℕ) :
    Module.finrank K (homogeneousSubmodule (Fin (N + 1)) K t) = (N + t).choose N := by
  classical
  have hs : {d : Fin (N + 1) →₀ ℕ | d.degree = t} =
      ↑((Finset.univ : Finset (Fin (N + 1))).finsuppAntidiag t) := by
    ext d; simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  rw [homogeneousSubmodule_eq_finsupp_supported, hs,
    (AddMonoidAlgebra.supportedEquivFinsupp _).finrank_eq, Module.finrank_finsupp_self]
  simp only [Finset.coe_sort_coe, Fintype.card_coe, Finset.card_finsuppAntidiag_nat_eq_choose,
    Finset.card_univ, Fintype.card_fin]
  rw [show N + 1 + t - 1 = N + t by omega, Nat.choose_symm_add]

/-- The Hilbert function of the zero ideal counts monomials. -/
private theorem hilbertFn_bot (N t : ℕ) :
    hilbertFn (⊥ : Ideal (MvPolynomial (Fin (N + 1)) K)) t = (N + t).choose N := by
  have h : degPart (⊥ : Ideal (MvPolynomial (Fin (N + 1)) K)) t = ⊥ := by
    ext x
    simp only [mem_degPart, Ideal.mem_bot, Submodule.mem_bot]
    exact Submodule.coe_eq_zero
  rw [hilbertFn_eq_finrank, (Submodule.quotEquivOfEqBot _ h).finrank_eq,
    finrank_homogeneousSubmodule]

/-- Multiplication by a form `y` of degree `e`, as a linear map from forms of degree `u` to
forms of degree `e + u`. -/
private noncomputable def mulForm (y : MvPolynomial σ K) {e : ℕ}
    (hy : y ∈ homogeneousSubmodule σ K e) (u : ℕ) :
    homogeneousSubmodule σ K u →ₗ[K] homogeneousSubmodule σ K (e + u) :=
  (LinearMap.mulLeft K y).restrict fun _ hx => SetLike.mul_mem_graded hy hx

/-- `mulForm y hy u` multiplies by `y`. -/
private theorem coe_mulForm (y : MvPolynomial σ K) {e : ℕ} (hy : y ∈ homogeneousSubmodule σ K e)
    (u : ℕ) (s : homogeneousSubmodule σ K u) :
    (mulForm y hy u s : MvPolynomial σ K) = y * s :=
  rfl

variable {J : Ideal (MvPolynomial σ K)} {y : MvPolynomial σ K} {e : ℕ}

/-- In degree `e + u`, the ideal `J + (y)` is spanned by the degree-`(e + u)` part of `J` and
by `y` times the forms of degree `u`, when `J` is homogeneous and `y` is a form of degree `e`. -/
private theorem degPart_sup_span_add (hJ : J.IsHomogeneous (homogeneousSubmodule σ K))
    (hy : y ∈ homogeneousSubmodule σ K e) (u : ℕ) :
    degPart (J ⊔ Ideal.span {y}) (e + u) =
      degPart J (e + u) ⊔ LinearMap.range (mulForm y hy u) := by
  classical
  apply le_antisymm
  · intro g hg
    rw [mem_degPart, Submodule.mem_sup] at hg
    obtain ⟨a, ha, b, hb, hab⟩ := hg
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hb
    have key : (g : MvPolynomial σ K) =
        (DirectSum.decompose (homogeneousSubmodule σ K) a (e + u) : MvPolynomial σ K) +
          y * (DirectSum.decompose (homogeneousSubmodule σ K) s u : MvPolynomial σ K) := by
      rw [← DirectSum.decompose_of_mem_same (homogeneousSubmodule σ K) g.2, ← hab,
        DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, mul_comm s y,
        DirectSum.coe_decompose_mul_of_left_mem_of_le _ hy (Nat.le_add_right e u),
        Nat.add_sub_cancel_left]
    rw [Submodule.mem_sup]
    refine ⟨⟨_, SetLike.coe_mem (DirectSum.decompose (homogeneousSubmodule σ K) a (e + u))⟩,
      (Ideal.IsHomogeneous.mem_iff _ hJ).mp ha (e + u),
      mulForm y hy u ⟨_, SetLike.coe_mem (DirectSum.decompose (homogeneousSubmodule σ K) s u)⟩,
      LinearMap.mem_range_self _ _, Subtype.ext ?_⟩
    rw [Submodule.coe_add, coe_mulForm, key]
  · refine sup_le (fun x hx => Ideal.mem_sup_left hx) ?_
    rintro _ ⟨s, rfl⟩
    exact Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self y))

/-- In degree `t < e`, adding a form of degree `e` to a homogeneous ideal changes nothing. -/
private theorem degPart_sup_span_of_lt (hJ : J.IsHomogeneous (homogeneousSubmodule σ K))
    (hy : y ∈ homogeneousSubmodule σ K e) {t : ℕ} (ht : t < e) :
    degPart (J ⊔ Ideal.span {y}) t = degPart J t := by
  classical
  apply le_antisymm
  · intro g hg
    rw [mem_degPart, Submodule.mem_sup] at hg
    obtain ⟨a, ha, b, hb, hab⟩ := hg
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hb
    have key : (g : MvPolynomial σ K) =
        (DirectSum.decompose (homogeneousSubmodule σ K) a t : MvPolynomial σ K) := by
      rw [← DirectSum.decompose_of_mem_same (homogeneousSubmodule σ K) g.2, ← hab,
        DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, mul_comm s y,
        DirectSum.coe_decompose_mul_of_left_mem_of_not_le _ hy (Nat.not_le.mpr ht), add_zero]
    rw [mem_degPart, key]
    exact (Ideal.IsHomogeneous.mem_iff _ hJ).mp ha t
  · exact fun x hx => Ideal.mem_sup_left hx

/-- If `y` is a nonzerodivisor modulo `J`, then the forms `s` of degree `u` with `y s ∈ J` are
exactly the forms of degree `u` in `J`. -/
private theorem ker_mkQ_comp_mulForm (hy : y ∈ homogeneousSubmodule σ K e)
    (hreg : ∀ s, y * s ∈ J → s ∈ J) (u : ℕ) :
    LinearMap.ker ((degPart J (e + u)).mkQ ∘ₗ mulForm y hy u) = degPart J u := by
  ext s
  rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, mem_degPart, mem_degPart, coe_mulForm]
  exact ⟨hreg _, fun h => Ideal.mul_mem_left _ _ h⟩

/-- The basic difference equation of Hilbert functions: if `J` is homogeneous and the form `y`
of degree `e` is a nonzerodivisor modulo `J`, then `h_{J + (y)}(e + u) = h_J(e + u) - h_J(u)`. -/
private theorem hilbertFn_sup_span_add [Finite σ] (hJ : J.IsHomogeneous (homogeneousSubmodule σ K))
    (hy : y ∈ homogeneousSubmodule σ K e) (hreg : ∀ s, y * s ∈ J → s ∈ J) (u : ℕ) :
    hilbertFn (J ⊔ Ideal.span {y}) (e + u) + hilbertFn J u = hilbertFn J (e + u) := by
  set P := degPart J (e + u)
  set Q := degPart (J ⊔ Ideal.span {y}) (e + u)
  set ψ := P.mkQ ∘ₗ mulForm y hy u
  have hPQ : P ≤ Q := fun x hx => Ideal.mem_sup_left hx
  have hrange : LinearMap.range ψ = Q.map P.mkQ := by
    have hQ : Q = P ⊔ LinearMap.range (mulForm y hy u) := degPart_sup_span_add hJ hy u
    rw [LinearMap.range_comp, hQ, Submodule.map_sup,
      Submodule.mkQ_map_self, bot_sup_eq]
  have h1 : hilbertFn J u = Module.finrank K (LinearMap.range ψ) := by
    rw [hilbertFn_eq_finrank, ← ker_mkQ_comp_mulForm hy hreg u]
    exact ψ.quotKerEquivRange.finrank_eq
  have h2 : hilbertFn (J ⊔ Ideal.span {y}) (e + u) =
      Module.finrank K ((homogeneousSubmodule σ K (e + u) ⧸ P) ⧸ Q.map P.mkQ) :=
    (Submodule.quotientQuotientEquivQuotient P Q hPQ).symm.finrank_eq
  rw [h1, h2, hrange, hilbertFn_eq_finrank]
  exact Submodule.finrank_quotient_add_finrank _

/-- The Hilbert series `∑_t h_I(t) T^t` of an ideal, with integer coefficients. -/
private noncomputable def hilbertSeries (I : Ideal (MvPolynomial σ K)) : PowerSeries ℤ :=
  PowerSeries.mk fun t => (hilbertFn I t : ℤ)

/-- If `J` is homogeneous and the form `y` of degree `e` is a nonzerodivisor modulo `J`, then
the Hilbert series of `J + (y)` is `(1 - T^e)` times that of `J`. -/
private theorem hilbertSeries_sup_span [Finite σ] (hJ : J.IsHomogeneous (homogeneousSubmodule σ K))
    (hy : y ∈ homogeneousSubmodule σ K e) (hreg : ∀ s, y * s ∈ J → s ∈ J) :
    hilbertSeries (J ⊔ Ideal.span {y}) = (1 - PowerSeries.X ^ e) * hilbertSeries J := by
  ext t
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
  simp only [hilbertSeries, PowerSeries.coeff_mk]
  split_ifs with h
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left, ← hilbertFn_sup_span_add hJ hy hreg u]
    push_cast
    ring
  · rw [sub_zero, hilbertFn_eq_finrank, hilbertFn_eq_finrank,
      degPart_sup_span_of_lt hJ hy (Nat.lt_of_not_le h)]

/-- The Hilbert series of the zero ideal of `K[X_0, …, X_N]` is `1 / (1 - T)^(N + 1)`. -/
private theorem one_sub_X_pow_mul_hilbertSeries_bot (N : ℕ) :
    (1 - PowerSeries.X) ^ (N + 1) *
      hilbertSeries (⊥ : Ideal (MvPolynomial (Fin (N + 1)) K)) = 1 := by
  have h : hilbertSeries (⊥ : Ideal (MvPolynomial (Fin (N + 1)) K)) =
      PowerSeries.mk fun t => ((N + t).choose N : ℤ) := by
    ext t
    simp [hilbertSeries, hilbertFn_bot]
  rw [h, mul_comm]
  exact PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one ℤ N

/-- If `y` is a nonzerodivisor on `R / J` (as a module), then `y s ∈ J` implies `s ∈ J`. -/
private theorem mem_of_mul_mem_of_isSMulRegular {R : Type*} [CommRing R] {I : Ideal R} {r : R}
    (h : IsSMulRegular (R ⧸ (I • ⊤ : Submodule R R)) r) (s : R) (hs : r * s ∈ I) : s ∈ I := by
  have hI : (I • ⊤ : Submodule R R) = I := by rw [Ideal.smul_eq_mul, Ideal.mul_top]
  have h0 : r • (Submodule.Quotient.mk s : R ⧸ (I • ⊤ : Submodule R R)) = r • 0 := by
    rw [← Submodule.Quotient.mk_smul, smul_zero, Submodule.Quotient.mk_eq_zero, hI, smul_eq_mul]
    exact hs
  have h1 := (Submodule.Quotient.mk_eq_zero _).mp (h h0)
  rwa [hI] at h1

/-- Hilbert series of the ideal generated by a weakly regular sequence of forms `y_i` of degrees
`e_i` in `K[X_0, …, X_N]`: it equals `∏ (1 - T^(e_i)) / (1 - T)^(N + 1)`. -/
private theorem one_sub_X_pow_mul_hilbertSeries_ofList (N : ℕ)
    (l : List (MvPolynomial (Fin (N + 1)) K × ℕ))
    (hhom : ∀ p ∈ l, p.1 ∈ homogeneousSubmodule (Fin (N + 1)) K p.2)
    (hreg : IsWeaklyRegular (MvPolynomial (Fin (N + 1)) K) (l.map Prod.fst)) :
    (1 - PowerSeries.X) ^ (N + 1) * hilbertSeries (Ideal.ofList (l.map Prod.fst)) =
      (l.map fun p => 1 - PowerSeries.X ^ p.2).prod := by
  induction l using List.reverseRecOn with
  | nil => simpa using one_sub_X_pow_mul_hilbertSeries_bot N
  | append_singleton l p ih =>
    rw [List.map_append, isWeaklyRegular_append_iff] at hreg
    obtain ⟨hreg1, hreg2⟩ := hreg
    rw [List.map_singleton, isWeaklyRegular_singleton_iff] at hreg2
    have hJ : (Ideal.ofList (l.map Prod.fst)).IsHomogeneous
        (homogeneousSubmodule (Fin (N + 1)) K) := by
      apply Ideal.homogeneous_span
      intro x hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      exact ⟨q.2, hhom q (List.mem_append_left _ hq)⟩
    rw [List.map_append, List.map_append, List.map_singleton, List.map_singleton,
      Ideal.ofList_append, Ideal.ofList_singleton,
      hilbertSeries_sup_span hJ (hhom p (List.mem_append_right _ (List.mem_singleton_self p)))
        (mem_of_mul_mem_of_isSMulRegular hreg2), List.prod_append, List.prod_singleton,
      mul_left_comm, ih (fun q hq => hhom q (List.mem_append_left _ hq)) hreg1, mul_comm]

end HilbertFunction

open HilbertFunction in
/-- **Eventual Hilbert function of a weakly regular sequence of forms.** Let $K$ be a
field and $f_1, \dots, f_n \in K[X_0, \dots, X_n]$ homogeneous of degrees $d_1, \dots, d_n$ forming
a (weakly) regular sequence. Then the Hilbert function of the ideal $(f_1, \dots, f_n)$ equals
$d_1 d_2 \cdots d_n$ in every sufficiently large degree. -/
theorem hilbertFn_eventually_eq_prod {K : Type*} [Field K] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin (n + 1)) K) (d : Fin n → ℕ)
    (hd : ∀ k, (f k).IsHomogeneous (d k))
    (hreg : IsWeaklyRegular (MvPolynomial (Fin (n + 1)) K) (List.ofFn f)) :
    ∃ T, ∀ t ≥ T, hilbertFn (Ideal.span (Set.range f)) t = ∏ k, d k := by
  classical
  set l := List.ofFn fun k => (f k, d k) with hl_def
  have hl : l.map Prod.fst = List.ofFn f := by
    rw [hl_def, List.map_ofFn]
    rfl
  have hspan : Ideal.ofList (List.ofFn f) = Ideal.span (Set.range f) := by
    change Ideal.span {r | r ∈ List.ofFn f} = _
    congr 1
    ext r
    exact List.mem_ofFn
  have hser := one_sub_X_pow_mul_hilbertSeries_ofList n l (by
      intro p hp
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hp
      exact (mem_homogeneousSubmodule _ _).mpr (hd k)) (hl ▸ hreg)
  rw [hl, hspan, hl_def, List.map_ofFn, List.prod_ofFn] at hser
  set H := hilbertSeries (Ideal.span (Set.range f))
  set P : Polynomial ℤ := ∏ k, ∑ j ∈ Finset.range (d k), Polynomial.X ^ j with hP_def
  have hP : (P : PowerSeries ℤ) = ∏ k, ∑ j ∈ Finset.range (d k), PowerSeries.X ^ j := by
    rw [hP_def]
    simp only [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod, map_sum, map_pow]
    simp [Polynomial.coeToPowerSeries.ringHom_apply]
  have hX : (1 - PowerSeries.X : PowerSeries ℤ) ≠ 0 := by
    intro h
    have h1 := PowerSeries.mk_one_mul_one_sub_eq_one ℤ
    rw [h, mul_zero] at h1
    exact zero_ne_one h1
  have h1 : (1 - PowerSeries.X) * H = (P : PowerSeries ℤ) := by
    apply mul_left_cancel₀ (pow_ne_zero n hX)
    calc (1 - PowerSeries.X) ^ n * ((1 - PowerSeries.X) * H)
        = (1 - PowerSeries.X) ^ (n + 1) * H := by ring
      _ = ∏ k, (1 - PowerSeries.X ^ d k) := hser
      _ = ∏ k, ((1 - PowerSeries.X) * ∑ j ∈ Finset.range (d k), PowerSeries.X ^ j) := by
        simp_rw [mul_neg_geom_sum]
      _ = (1 - PowerSeries.X) ^ n * (P : PowerSeries ℤ) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hP]
  have h2 : H = PowerSeries.mk 1 * (P : PowerSeries ℤ) := by
    calc H = (PowerSeries.mk 1 * (1 - PowerSeries.X)) * H := by
          rw [PowerSeries.mk_one_mul_one_sub_eq_one, one_mul]
      _ = PowerSeries.mk 1 * ((1 - PowerSeries.X) * H) := mul_assoc _ _ _
      _ = PowerSeries.mk 1 * (P : PowerSeries ℤ) := by rw [h1]
  refine ⟨P.natDegree, fun t ht => ?_⟩
  have h3 : (hilbertFn (Ideal.span (Set.range f)) t : ℤ) =
      ∑ i ∈ Finset.range (t + 1), P.coeff i := by
    have h := congrArg (PowerSeries.coeff t) h2
    rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    simpa [H, hilbertSeries, Polynomial.coeff_coe] using h
  have h4 : ∑ i ∈ Finset.range (t + 1), P.coeff i = P.eval 1 := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le ht)]
    simp
  have h5 : P.eval 1 = ∏ k, (d k : ℤ) := by
    simp [hP_def, Polynomial.eval_prod, Polynomial.eval_finsetSum]
  exact_mod_cast h3.trans (h4.trans h5)

end MathlibExt.AlgebraicGeometry.Bezout
