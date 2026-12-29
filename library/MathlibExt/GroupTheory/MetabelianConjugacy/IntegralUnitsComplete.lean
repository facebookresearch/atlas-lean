/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.GroupTheory.MetabelianConjugacy.IntegralUnits

/-!
# Completeness of the check for independent integral units

For a duplicate-free list of indices from a finite variable type, a coded family of
independent units integral with integral inverses on that list has data passing the check
(`chk_complete`).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.MetabelianConjugacy.Internal

noncomputable section

open FreeAbelianGroup (of)

variable {A M G I J : Type} [CommGroup A] [AddCommGroup M] [Group G]

namespace OrbitReduction

open PolynomialSearch

variable {B : Type} [AddCommGroup B] [Module (Pol I) B]

variable {s t : List I} {x y z : B}

variable (K : Submodule (Pol I) (Row I J))

namespace ExtraVariable

variable {D : Type} [AddCommGroup D] [Module (Pol (Option I)) D]

variable {D' : Type} [AddCommGroup D'] [Module (Pol I) D']

namespace Eliminate

variable {R E H : Type} [CommRing R] [AddCommGroup E] [Module R E]
  [AddCommGroup H] [Module R H]

variable (T : Module.End R E) (U : Submodule R E)

variable [DecidableEq I]

section Ann

variable {V D : Type} [AddCommGroup V] [Module (Pol I) V]

namespace Separation
open Rank

variable {D : Type} [CommRing D]

variable [Finite I] [Primcodable I]

variable {Z : Type} [Primcodable Z]

open MathlibExt.GroupTheory.MetabelianConjugacy.Internal.RatCode
open MathlibExt.GroupTheory.MetabelianConjugacy.Internal.UnitIndependence

private theorem lookup_map_univ [Fintype I] (f : I → Mc) (i : I) :
    (((Finset.univ : Finset I).toList).map fun i => (i, f i)).lookup i = some (f i) := by
  have hmem : i ∈ (Finset.univ : Finset I).toList := Finset.mem_toList.mpr (Finset.mem_univ i)
  generalize (Finset.univ : Finset I).toList = l at hmem
  induction l with
  | nil => simp at hmem
  | cons a l ih =>
    by_cases h : i = a
    · subst h; simp [List.lookup]
    · have : (i == a) = false := by simpa using h
      simp only [List.map_cons, List.lookup, this]
      exact ih ((List.mem_cons.mp hmem).resolve_left h)

private theorem getD_finRange_map {M : Type*} {m : ℕ} (f : Fin m → M) (d : M) (j : Fin m) :
    ((List.finRange m).map f).getD j d = f j := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

private theorem mval_evCode_hom {D : ℕ} {L : List (Scalar I)} (ρ : AlgebraQ L →+* Matrix (Fin D)
    (Fin D) ℚ)
    {X : List (I × Mc)} (hX : ∀ i, mval D (lookupM X i) = ρ (letter L i)) (c : Scalar I) :
    mval D (evCode D X c) = ρ (valueOf L c) := by
  have hmono : ∀ w : List I, mval D (evWord D X w) = ρ (Ideal.Quotient.mk (ideal L) (mono w)) := by
    intro w
    rw [mval_evWord]
    induction w with
    | nil => simp [mono]
    | cons i w ih =>
      simp only [List.map_cons, List.prod_cons, mono] at ih ⊢
      rw [ih, hX, map_mul, map_mul]
      rfl
  induction c with
  | nil => rw [mval_evCode_nil, valueOf, scalar_nil, map_zero, map_zero]
  | cons t l ih =>
    obtain ⟨w, u, b⟩ := t
    cases u
    have hv : valueOf L ((w, (), b) :: l) =
        Ideal.Quotient.mk (ideal L) (cond b (mono w) (-mono w)) + valueOf L l := by
      rw [valueOf, scalar_cons, map_add]; rfl
    rw [mval_evCode_cons, ih, hv, map_add]
    cases b
    · simp only [cond_false]; rw [hmono, map_neg, map_neg]
    · simp only [cond_true]; rw [hmono]

/-- For a duplicate-free list of indices in a finite variable type, a coded family whose
members there are units integral with integral inverses over `ℤ` and have distinct products
of powers has a certificate passing `Chk`. -/
theorem chk_complete (s : List I) (hs : s.Nodup) (p : Family I) (hint : integral s p)
    (hg : good s p) : ∃ cc : CC I, Chk s p cc := by
  classical
  haveI : Fintype I := Fintype.ofFinite I
  set n := s.length with hn
  have hU := hg.1
  let u : Fin n → (AlgebraQ p.1)ˣ := fun k => (hU _ (List.get_mem s k)).unit
  have hu : ∀ k, (u k : AlgebraQ p.1) = member p (s.get k) := fun k =>
    (hU _ (List.get_mem s k)).unit_spec
  have hind := (distinct_iff s hs (member p) u hu).mp hg.2
  have hint' : ∀ k, IsIntegral ℤ (u k : AlgebraQ p.1) ∧
      IsIntegral ℤ ((u k)⁻¹ : (AlgebraQ p.1)ˣ).val := by
    intro k
    obtain ⟨h1, b, hb, h2⟩ := hint _ (List.get_mem s k)
    refine ⟨by rw [hu]; exact h1, ?_⟩
    have h3 : (u k : AlgebraQ p.1) * b = 1 := by rw [hu]; exact hb
    have : ((u k)⁻¹ : (AlgebraQ p.1)ˣ).val = b := by
      calc ((u k)⁻¹ : (AlgebraQ p.1)ˣ).val =
            ((u k)⁻¹ : (AlgebraQ p.1)ˣ).val * ((u k : AlgebraQ p.1) * b) := by rw [h3, mul_one]
        _ = b := by rw [← mul_assoc, Units.inv_mul, one_mul]
    rw [this]; exact h2
  have hft : Algebra.FiniteType ℤ (AlgebraQ p.1) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℤ (ideal p.1))
      (Ideal.Quotient.mkₐ_surjective ℤ _)
  have : @Algebra.FiniteType ℤ (AlgebraQ p.1) _ _ (Ring.toIntAlgebra _) := by
    convert! hft using 1 <;> exact Subsingleton.elim _ _
  obtain ⟨D, C, _, _, bC, π, hfaith⟩ := exists_faithful u hint' hind
  obtain ⟨Ct⟩ := complete u bC π hint' hfaith
  set ρ := (Algebra.leftMulMatrix bC).toRingHom.comp π with hρ
  set X : List (I × Mc) :=
    ((Finset.univ : Finset I).toList).map fun i => (i, mcode D (ρ (letter p.1 i))) with hX
  have hlook : ∀ i, mval D (lookupM X i) = ρ (letter p.1 i) := fun i => by
    rw [lookupM, hX, lookup_map_univ, Option.getD_some, mval_mcode]
  have hev := mval_evCode_hom ρ hlook
  obtain ⟨φ, hφ⟩ := exists_dual Ct.L Ct.indep
  -- span coefficients
  have hco : ∀ k : Fin n, ∃ (α : Fin Ct.r → ℚ) (β : Fin Ct.q → ℚ),
      (Pi.single k 1 : Fin n → ℚ) = ∑ j, α j • (fun t => (Ct.z j t : ℚ)) +
        ∑ l, β l • (fun t => (Ct.y l t : ℚ)) := by
    intro k
    have hk : (Pi.single k 1 : Fin n → ℚ) ∈ Submodule.span ℚ
        (Set.range (fun j => fun i => (Ct.z j i : ℚ)) ∪ Set.range (fun l => fun i =>
            (Ct.y l i : ℚ))) :=
      Ct.span ▸ Submodule.mem_top
    rw [Submodule.span_union, Submodule.mem_sup] at hk
    obtain ⟨x, hx, w, hw, hxw⟩ := hk
    obtain ⟨α, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hx
    obtain ⟨β, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hw
    exact ⟨α, β, hxw.symm⟩
  choose α β hαβ using hco
  set N := Finset.univ.sup fun j => nilpotencyClass (Ct.L j) with hN
  have hLN : ∀ j, Ct.L j ^ N = 0 := fun j =>
    pow_eq_zero_of_le (Finset.le_sup (f := fun j => nilpotencyClass (Ct.L j)) (Finset.mem_univ j))
      (pow_nilpotencyClass (Ct.nil j))
  set Winv : List Mc := (List.range n).map fun k =>
    if h : k < n then mcode D (ρ ((u ⟨k, h⟩)⁻¹ : (AlgebraQ p.1)ˣ)) else [] with hWinv
  set zs : List (List Zc) := (List.finRange Ct.r).map fun j =>
    (List.finRange n).map fun k => zcode (Ct.z j k) with hzs
  set Ls : List Mc := (List.finRange Ct.r).map fun j => mcode D (Ct.L j) with hLs
  set φs : List Mc := (List.finRange Ct.r).map fun a => mcode D (φ a) with hφs
  set ys : List (List Zc) := (List.finRange Ct.q).map fun l =>
    (List.finRange n).map fun k => zcode (Ct.y l k) with hys
  set co : List (List Qc × List Qc) := (List.finRange n).map fun k =>
    ((List.finRange Ct.r).map fun j => qcode (α k j),
      (List.finRange Ct.q).map fun l => qcode (β k l)) with hco'
  set Rs : List Qc := (List.finRange Ct.q).map fun l => qcode (Ct.R l) with hRs
  set cc : CC I := ((D, X), (Winv, zs, Ls, φs, N), (ys, co, Rs, Ct.T)) with hcc
  refine ⟨cc, ?_⟩
  have gd : ∀ {M : Type} {m : ℕ} (f : Fin m → M) (d : M) (j : ℕ) (hj : j < m),
      ((List.finRange m).map f).getD j d = f ⟨j, hj⟩ := fun f d j hj =>
    getD_finRange_map f d ⟨j, hj⟩
  have hzsl : zs.length = Ct.r := by simp [hzs]
  have hysl : ys.length = Ct.q := by simp [hys]
  have hWs : ∀ k : Fin n, mval D ((wsOf s p cc).getD k []) = ρ (u k) := by
    intro k
    rw [wsOf, List.getD_eq_getElem _ _ (by simpa [hn] using k.2)]
    simp only [List.getElem_map]
    rw [hu, member_eq]
    exact hev _
  have hWinvk : ∀ k : Fin n, mval D (Winv.getD k []) = ρ ((u k)⁻¹ : (AlgebraQ p.1)ˣ) := by
    intro k
    rw [hWinv, List.getD_eq_getElem _ _ (by simpa [hn] using k.2)]
    simp only [List.getElem_map, List.getElem_range, dif_pos k.2, Fin.eta]
    exact mval_mcode _ _
  have hlen : (wsOf s p cc).length = n := by simp [wsOf, hn]
  have hmatc := matE_eq ρ u (wsOf s p cc) Winv hlen fun k => ⟨hWs k, hWinvk k⟩
  have hzat : ∀ (j : ℕ) (hj : j < Ct.r) (k : Fin n), zat zs j k = Ct.z ⟨j, hj⟩ k := by
    intro j hj k
    rw [zat, hzs, gd _ _ j hj, gd _ _ k k.2, zval_zcode]
  have hyat : ∀ (l : ℕ) (hl : l < Ct.q) (k : Fin n), zat ys l k = Ct.y ⟨l, hl⟩ k := by
    intro l hl k
    rw [zat, hys, gd _ _ l hl, gd _ _ k k.2, zval_zcode]
  have hzfun : ∀ (j : ℕ) (hj : j < Ct.r), (fun k : Fin n => zval ((zs.getD j []).getD k (0, 0))) =
      Ct.z ⟨j, hj⟩ := fun j hj => funext fun k => hzat j hj k
  have hyfun : ∀ (l : ℕ) (hl : l < Ct.q), (fun k : Fin n => zval ((ys.getD l []).getD k (0, 0))) =
      Ct.y ⟨l, hl⟩ := fun l hl => funext fun k => hyat l hl k
  have hLs : ∀ (j : ℕ) (hj : j < Ct.r), mval D (Ls.getD j []) = Ct.L ⟨j, hj⟩ := fun j hj => by
    rw [hLs, gd _ _ j hj, mval_mcode]
  dsimp only [Chk]
  simp only [cc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the assigned matrices commute
    intro a ha b hb
    rw [hX] at ha hb
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb
    rw [meq_iff, mval_mmul, mval_mmul, mval_mcode, mval_mcode, ← map_mul, ← map_mul, mul_comm]
  · -- the relations vanish
    intro g hg
    rw [meq_iff, hev, mval_mzero]
    have : valueOf p.1 g = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span ⟨g, hg, rfl⟩)
    rw [this, map_zero]
  · -- inverses
    intro k hk
    have hk' : k < n := List.mem_range.mp hk
    rw [meq_iff, mval_mmul, mval_mone]
    have h1 := hWs ⟨k, hk'⟩
    have h2 := hWinvk ⟨k, hk'⟩
    simp only at h1 h2
    rw [h1, h2, ← map_mul, Units.mul_inv, map_one]
  · -- nilpotency
    intro j hj
    have hj' : j < Ct.r := by simpa [hzsl] using hj
    rw [meq_iff, mval_mpow, hLs j hj', mval_mzero, hLN]
  · -- exponentials
    intro j hj
    have hj' : j < Ct.r := by simpa [hzsl] using hj
    rw [meq_iff, mval_expM, hLs j hj', ← IsNilpotent.exp_eq_sum (hLN _), Ct.exp, ← hzfun j hj',
      hmatc]
  · -- commuting logarithms
    intro j hj j' hj'
    have h1 : j < Ct.r := by simpa [hzsl] using hj
    have h2 : j' < Ct.r := by simpa [hzsl] using hj'
    rw [meq_iff, mval_mmul, mval_mmul, hLs j h1, hLs j' h2]
    exact Ct.comm _ _
  · -- duals
    intro a ha b hb
    have h1 : a < Ct.r := by simpa [hzsl] using ha
    have h2 : b < Ct.r := by simpa [hzsl] using hb
    rw [qeq_iff, qval_pairM, hLs b h2, hφs, gd _ _ a h1, mval_mcode, hφ, apply_ite qval,
      qval_qone, qval_qzero]
    by_cases h : a = b
    · subst h; simp
    · have : (⟨a, h1⟩ : Fin Ct.r) ≠ ⟨b, h2⟩ := fun h' => h (Fin.mk.inj_iff.mp h')
      simp [h, this]
  · -- span coefficients
    intro k hk t ht
    have hk' : k < n := List.mem_range.mp hk
    have ht' : t < n := List.mem_range.mp ht
    have h := congrFun (hαβ ⟨k, hk'⟩) ⟨t, ht'⟩
    rw [qeq_iff, qval_qadd, qval_qsum, qval_qsum, List.map_map, List.map_map, apply_ite qval,
      qval_qone, qval_qzero, hzsl, hysl, sum_range_fin, sum_range_fin]
    have hco1 : co.getD k ([], []) = ((List.finRange Ct.r).map fun j => qcode (α ⟨k, hk'⟩ j),
        (List.finRange Ct.q).map fun l => qcode (β ⟨k, hk'⟩ l)) := by
      rw [hco', gd _ _ k hk']
    simp only [Pi.single_apply, Fin.mk.injEq, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h
    rw [hco1]
    simp only [Function.comp_apply, qval_qmul, qval_qofZ, gd _ _ _ (Fin.is_lt _), qval_qcode,
      Fin.eta]
    refine Eq.trans ?_ h.symm
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [← zat, hzat j j.2 ⟨t, ht'⟩]
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [← zat, hyat l l.2 ⟨t, ht'⟩]
  · -- bounds
    intro l hl
    have hl' : l < Ct.q := by simpa [hysl] using hl
    have hR : Rs.getD l qzero = qcode (Ct.R ⟨l, hl'⟩) := by rw [hRs, gd _ _ l hl']
    obtain ⟨b1, b2⟩ := Ct.bound ⟨l, hl'⟩
    refine ⟨?_, ?_⟩
    · rw [qle_iff, qval_mentry, hR, qval_qcode, ← hmatc, hyfun l hl']
      exact b1
    · rw [qle_iff, qval_mentry, hR, qval_qcode, ← hmatc]
      have : (fun k : Fin n => zval ((negV (ys.getD l [])).getD k (0, 0))) = -Ct.y ⟨l, hl'⟩ := by
        funext k; rw [zval_negV, Pi.neg_apply, ← hyat l hl' k]; rfl
      rw [this]
      exact b2
  · exact Ct.Tpos
  · -- the net
    intro c hc
    by_cases hb : ∀ l ∈ List.range ys.length, ¬ bnd Ct.T (c.getD l (0, 0))
    · exact Or.inl hb
    · right
      push_neg at hb
      obtain ⟨l0, hl0, hbl0⟩ := hb
      obtain ⟨hlen_c, hent⟩ := (mem_box _ _ c).mp hc
      let c' : Fin Ct.q → ℤ := fun l => zval (c.getD l (0, 0))
      have hc'T : ∀ l, |c' l| ≤ Ct.T := fun l => by
        have hl : (l : ℕ) < c.length := by rw [hlen_c, hysl]; exact l.2
        have := hent (c.getD l (0,
            0)) (by rw [List.getD_eq_getElem _ _ hl]; exact List.getElem_mem hl)
        simp only [c', zval]
        rw [abs_le]
        constructor <;> omega
      have hl0' : l0 < Ct.q := by simpa [hysl] using hl0
      have hbnd : |c' ⟨l0, hl0'⟩| = Ct.T := by
        simp only [c', zval]
        unfold bnd at hbl0
        rcases hbl0 with h | h
        · rw [h]; push_cast; rw [abs_of_nonneg (by omega)]; ring
        · rw [h]; push_cast; rw [abs_of_nonpos (by omega)]; ring
      obtain ⟨m, hm⟩ := Ct.net c' hc'T ⟨⟨l0, hl0'⟩, hbnd⟩
      refine ⟨m, ?_⟩
      have hcombo : mat ρ u (∑ l,
          c' l • Ct.y l) = mval D (matE D (wsOf s p cc) Winv (combo n ys c)) := by
        rw [← hmatc]
        congr 1
        funext k
        rw [zval_combo n ys c k k.2, Finset.sum_apply, hysl, Finset.sum_range]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Pi.smul_apply, smul_eq_mul, ← hyat l l.2 k]
        rfl
      have hP : qval (qprod ((List.range ys.length).map fun l => Rs.getD l qzero)) =
          ∏ l : Fin Ct.q, Ct.R l := by
        rw [hysl, qval_qprod_range]
        refine Finset.prod_congr rfl fun l _ => ?_
        rw [hRs, gd _ _ l l.2, qval_qcode]
      have hnetc : ∀ M : Mc, (∏ l : Fin Ct.q, Ct.R l) ^ m * (D : ℚ) ^ 2 <
          (Matrix.trace (mval D M ^ m)) ^ 2 →
          netc D (qprod ((List.range ys.length).map fun l => Rs.getD l qzero)) M m := by
        intro M hM
        unfold netc
        rw [qlt_iff, qval_qmul, qval_qmul, qval_qpowc, hP, qval_mtrace, mval_mpow]
        have hDD : qval ((D * D, 0), 0) = (D : ℚ) ^ 2 := by simp [qval, zval]; ring
        rw [hDD, ← sq]
        exact hM
      rcases hm with hm | hm
      · left
        apply hnetc
        rw [← hcombo]
        exact hm
      · right
        apply hnetc
        have : mat ρ u (-∑ l, c' l • Ct.y l) =
            mval D (matE D (wsOf s p cc) Winv (negV (combo n ys c))) := by
          rw [← hmatc]
          congr 1
          funext k
          rw [zval_negV, zval_combo n ys c k k.2, Pi.neg_apply, Finset.sum_apply, hysl,
            Finset.sum_range]
          congr 1
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Pi.smul_apply, smul_eq_mul, ← hyat l l.2 k]
          rfl
        rw [← this]
        exact hm

end Separation

end Ann

end Eliminate

end ExtraVariable

end OrbitReduction

end

end MathlibExt.GroupTheory.MetabelianConjugacy.Internal
