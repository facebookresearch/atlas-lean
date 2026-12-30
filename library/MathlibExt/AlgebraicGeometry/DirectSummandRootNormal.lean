/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DirectSummandTower
public import MathlibExt.AlgebraicGeometry.DirectSummandNormal
public import MathlibExt.RingTheory.RegularLocalRing.AdjoinRoot

/-!
# Divisibility in a tower of roots of regular parameters

Over a regular local ring, the iterated root tower on a minimal list of generators of the maximal
ideal is integral, and in it `a` divides `x` whenever `a ^ p` divides `x ^ p`
(`integral_and_pow_dvd`).

Source: B. Bhatt, *On the direct summand conjecture and its derived variant*
(arXiv:1608.08882v2, 2017, proof of Proposition 5.2, unramified case).
-/

open IsLocalRing Polynomial

namespace DirectSummandAux.Internal.RootTower

universe u

private def Minimal {R : Type*} [CommRing R] [IsLocalRing R] (ys : List R) : Prop :=
  Ideal.span {z | z ∈ ys} = maximalIdeal R ∧ ys.length = (maximalIdeal R).spanFinrank

private def Approx {R : Type u} [CommRing R] (B : CommAlgCat.{u} R) (xs : List R) : Prop :=
  ∀ (s : Set B), s.Finite → ∃ (T : Type u) (_ : CommRing T) (_ : Algebra R T)
    (_ : IsRegularLocalRing T) (_ : Module.Finite R T) (f : T →ₐ[R] B) (zs : List T),
    Minimal (xs.map (algebraMap R T) ++ zs) ∧ s ⊆ Set.range f

private theorem Minimal.perm {R : Type*} [CommRing R] [IsLocalRing R]
    {xs ys : List R} (h : Minimal xs) (e : xs.Perm ys) : Minimal ys := by
  have he : {z | z ∈ ys} = {z | z ∈ xs} := Set.ext fun _ => e.mem_iff.symm
  exact ⟨he.symm ▸ h.1, e.length_eq.symm.trans h.2⟩

private theorem param_not_square {A : Type*} [CommRing A] [IsRegularLocalRing A]
    (x : A) (ys : List A) (h : Minimal (x :: ys)) : x ∉ maximalIdeal A ^ 2 := by
  classical
  let N := Ideal.span {z | z ∈ ys}
  let M := maximalIdeal A
  have hle : N ≤ M := (Ideal.span_mono (show {z | z ∈ ys} ⊆ {z | z ∈ x :: ys} from
    fun _ hz => List.mem_cons_of_mem x hz)).trans h.1.le
  intro hx
  have hge : M ≤ N := by
    apply Submodule.le_of_le_smul_of_le_jacobson (I := M) (IsNoetherian.noetherian M)
    · rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
    · refine h.1.ge.trans (Ideal.span_le.mpr ?_)
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Submodule.mem_sup_right (by rw [Ideal.smul_eq_mul, ← pow_two]; exact hx)
      · exact Submodule.mem_sup_left (Ideal.subset_span hy)
  have hN : Ideal.span (ys.toFinset : Set A) = maximalIdeal A := by
    have he : (ys.toFinset : Set A) = {z | z ∈ ys} := by ext; simp
    rw [he]
    exact le_antisymm hle hge
  have hcard := Submodule.spanFinrank_span_le_ncard_of_finite (R := A) ys.toFinset.finite_toSet
  change (Ideal.span (ys.toFinset : Set A)).spanFinrank ≤ _ at hcard
  rw [hN, Set.ncard_coe_finset, ← h.2, List.length_cons] at hcard
  exact (Nat.not_succ_le_self _) (hcard.trans ys.toFinset_card_le)

private theorem replace_param {A : Type*} [CommRing A] [IsRegularLocalRing A]
    (p : ℕ) (hp : 0 < p) (x : A) (ys : List A) (h : Minimal (x :: ys)) (n : ℕ) :
    ∃ _ : IsRegularLocalRing (Stage p x n),
      Minimal (AdjoinRoot.root (poly p x n) :: ys.map (algebraMap A (Stage p x n))) := by
  have hx : x ∈ maximalIdeal A := h.1.le (Ideal.subset_span (List.mem_cons_self ..))
  let g := poly p x n
  let T := Stage p x n
  let f := algebraMap A T
  let t := AdjoinRoot.root g
  have hm : g.Monic := monic_X_pow_sub_C _ (pow_ne_zero n hp.ne')
  have hdeg : g.natDegree = p ^ n := natDegree_X_pow_sub_C ..
  have hpos := pow_pos hp n
  have hcoeff (i : ℕ) (hi : i < g.natDegree) : g.coeff i ∈ maximalIdeal A := by
    rw [hdeg] at hi
    simp only [g, poly, coeff_sub, coeff_X_pow, ite_eq_right hi.ne, coeff_C, zero_sub,
      neg_mem_iff]
    split
    · exact hx
    · exact Ideal.zero_mem _
  have hzero : g.coeff 0 ∉ maximalIdeal A ^ 2 := by
    simpa [g, poly, coeff_X_pow, hpos.ne] using param_not_square x ys h
  obtain ⟨hreg, hdim⟩ :=
    IsRegularLocalRing.adjoinRoot_of_monic_of_coeff_mem_maximalIdeal_of_coeff_zero_not_mem_sq
      A g hm (by rw [hdeg]; exact hpos) hcoeff hzero
  have : IsRegularLocalRing T := hreg
  have : Module.Finite A T := hm.finite_adjoinRoot
  let K := maximalIdeal T
  have hc : K.under A = maximalIdeal A := eq_maximalIdeal
    (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := A) K)
  have hc' (r : A) : f r ∈ K ↔ r ∈ maximalIdeal A := by
    change r ∈ K.under A ↔ _
    rw [hc]
  have ht : t ∈ K := (maximalIdeal.isMaximal T).isPrime.mem_of_pow_mem (p ^ n)
    (by rw [show t ^ (p ^ n) = f x from root_pow p x n]; exact (hc' x).mpr hx)
  refine ⟨hreg, ?_, ?_⟩
  · let L := Ideal.span {z | z ∈ t :: ys.map f}
    have htl : t ∈ L := Ideal.subset_span (List.mem_cons_self ..)
    have hle : maximalIdeal A ≤ L.comap f := by
      refine h.1.ge.trans (Ideal.span_le.mpr ?_)
      intro y hy
      apply Ideal.mem_comap.mpr
      rcases List.mem_cons.mp hy with rfl | hy
      · rw [← root_pow p _ n]
        exact Ideal.pow_mem_of_mem _ htl _ hpos
      · exact Ideal.subset_span (List.mem_cons_of_mem _ (List.mem_map_of_mem hy))
    change L = K
    apply le_antisymm
    · refine Ideal.span_le.mpr ?_
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ht
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
      exact (hc' r).mpr (h.1.le (Ideal.subset_span (List.mem_cons_of_mem _ hr)))
    · intro y hy
      obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective y
      have hd : t ∣ AdjoinRoot.mk g q - f (q.coeff 0) := by
        have e := map_dvd (AdjoinRoot.mk g) (Polynomial.X_dvd_sub_C (p := q))
        rw [AdjoinRoot.mk_X, map_sub, AdjoinRoot.mk_C] at e
        exact e
      have hdiff := Ideal.mem_span_singleton.mpr hd
      have hdiff' := (Ideal.span_singleton_le_iff_mem K).mpr ht hdiff
      have hr : q.coeff 0 ∈ maximalIdeal A := (hc' _).mp (by simpa using K.sub_mem hy hdiff')
      simpa using L.add_mem ((Ideal.span_singleton_le_iff_mem L).mpr htl hdiff)
        (show f (q.coeff 0) ∈ L from hle hr)
  · have e : (maximalIdeal T).spanFinrank = (maximalIdeal A).spanFinrank := by
      rw [← IsRegularLocalRing.spanFinrank_maximalIdeal,
        ← IsRegularLocalRing.spanFinrank_maximalIdeal] at hdim
      exact_mod_cast hdim
    rw [List.length_cons, List.length_map]
    exact h.2.trans e.symm

private theorem approx_step {R : Type u} [CommRing R] (p : ℕ) (hp : 0 < p)
    (B : CommAlgCat.{u} R) (x : R) (xs : List R) (h : Approx B (x :: xs)) :
    Approx (extend p B x) xs := by
  classical
  intro s hs
  let : Fintype s := hs.fintype
  let y := algebraMap R B x
  let E := extend p B x
  let j : B →ₐ[R] E :=
    { algebraMap B (Carrier p y) with commutes' := fun _ => rfl }
  choose i a ha using fun z : s => DirectLimit.exists_eq_mk (transition p y) z.val
  let n := Finset.univ.sup i
  have hi (z : s) : i z ≤ n := Finset.le_sup (f := i) (Finset.mem_univ z)
  let b (z : s) := transition p y (i z) n (hi z) (a z)
  have hb (z : s) : incl p y n (b z) = z.val :=
    (DirectLimit.Algebra.of_f (f := transition p y) (hi z) (a z)).trans (ha z).symm
  choose q hq using fun z : s => AdjoinRoot.mk_surjective (b z)
  let Cfs : Set B := ⋃ z : s, (q z).coeff '' (↑(q z).support : Set ℕ)
  have hCfs : Cfs.Finite := Set.finite_iUnion fun z => (q z).support.finite_toSet.image _
  obtain ⟨T, _, _, _, _, f, zs, hmin, hsub⟩ := h Cfs hCfs
  let t := algebraMap R T x
  let W := Stage p t n
  let w := AdjoinRoot.root (poly p t n)
  let l := algebraMap T W
  obtain ⟨hreg, hmin'⟩ := replace_param p hp t (xs.map (algebraMap R T) ++ zs) hmin n
  have : Module.Finite T W := (monic_X_pow_sub_C t (pow_ne_zero n hp.ne')).finite_adjoinRoot
  have : Module.Finite R W := Module.Finite.trans T W
  let F : T →ₐ[R] E := j.comp f
  have ht : F t = j y := congrArg j (f.commutes x)
  let u : E := root p y n
  have hr : (poly p t n).eval₂ F.toRingHom u = 0 := by
    simp only [poly, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    apply sub_eq_zero.mpr
    change u ^ (p ^ n) = F t
    rw [ht]
    change incl p y n (AdjoinRoot.root (poly p y n)) ^ (p ^ n) = algebraMap B (Carrier p y) y
    rw [← map_pow, root_pow, AlgHom.commutes]
  let G : W →ₐ[R] E := AdjoinRoot.liftAlgHom (poly p t n) F u hr
  refine ⟨W, inferInstance, inferInstance, hreg, inferInstance, G, w :: zs.map l, ?_, ?_⟩
  · have e : (xs.map (algebraMap R T) ++ zs).map l =
        xs.map (algebraMap R W) ++ zs.map l := by
      rw [List.map_append, List.map_map]
      rfl
    rw [e] at hmin'
    exact hmin'.perm List.perm_middle.symm
  · intro r hr'
    let z : s := ⟨r, hr'⟩
    let v : B[X] →+* E := (incl p y n).toRingHom.comp (AdjoinRoot.mk (poly p y n))
    have hX : v X ∈ Set.range G := by
      refine ⟨w, ?_⟩
      exact AdjoinRoot.liftAlgHom_root (poly p t n) F u hr
    have hC (m : ℕ) (hm : m ∈ (q z).support) : v (C ((q z).coeff m)) ∈ Set.range G := by
      obtain ⟨c, hc⟩ := hsub (show (q z).coeff m ∈ Cfs from
        Set.mem_iUnion.mpr ⟨z, m, hm, rfl⟩)
      refine ⟨AdjoinRoot.of (poly p t n) c, ?_⟩
      refine (AdjoinRoot.liftAlgHom_of (poly p t n) F u hr c).trans ?_
      change j (f c) = v (C ((q z).coeff m))
      rw [hc]
      change algebraMap B (Carrier p y) _ = incl p y n (AdjoinRoot.mk _ (C _))
      rw [AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq, AlgHom.commutes]
    have hq' : v (q z) ∈ G.range := by
      rw [← Polynomial.sum_monomial_eq (q z), Polynomial.sum_def, map_sum]
      refine G.range.sum_mem fun m hm => ?_
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
      exact G.range.mul_mem (hC m hm) (G.range.pow_mem hX _)
    have er : v (q z) = r := by
      change incl p y n (AdjoinRoot.mk _ (q z)) = z.val
      rw [hq, hb]
    exact er ▸ hq'

private theorem approx_chain {R : Type u} [CommRing R] [IsRegularLocalRing R]
    (p : ℕ) (hp : 0 < p) (xs ys : List R) (h : Minimal (ys ++ xs)) :
    Approx (chain p xs) ys := by
  induction xs generalizing ys with
  | nil =>
    intro s _
    refine ⟨R, inferInstance, inferInstance, inferInstance, inferInstance,
      AlgHom.id R R, [], ?_, ?_⟩
    · simpa using h
    · exact fun r _ => ⟨r, rfl⟩
  | cons x xs ih =>
    apply approx_step p hp (chain p xs) x ys
    exact ih (x :: ys) (h.perm List.perm_middle)

/-- For regular `R`, the tower on minimal generators is integral, and `a ^ p ∣ x ^ p → a ∣ x`. -/
public theorem integral_and_pow_dvd {R : Type u} [CommRing R] [IsRegularLocalRing R]
    (p : ℕ) (hp : p.Prime) (xs : List R) (hgen : Ideal.ofList xs = maximalIdeal R)
    (hlen : xs.length = (maximalIdeal R).spanFinrank) :
    let B := chain p xs
    Algebra.IsIntegral R B ∧ ∀ a x : B, a ^ p ∣ x ^ p → a ∣ x := by
  intro B
  have h := approx_chain p hp.pos xs [] ⟨hgen, hlen⟩
  have : Module.FaithfullyFlat R B := chain_flat p hp.pos _
  constructor
  · constructor
    intro b
    obtain ⟨T, _, _, _, _, f, _, _, hs⟩ := h {b} (Set.finite_singleton b)
    obtain ⟨y, hy⟩ := hs (Set.mem_singleton b)
    rw [← hy]
    exact (Algebra.IsIntegral.isIntegral y).map f
  intro a x hd
  obtain ⟨z, hz⟩ := hd
  obtain ⟨T, _, _, _, _, f, _, -, hs⟩ := h {a, x, z} (by simp)
  have := IsRegularLocalRing.isDomain T
  have : IsIntegrallyClosed T := regular_normal T
  have hinj : Function.Injective f := by
    apply (RingHom.injective_iff_ker_eq_bot f.toRingHom).mpr
    apply Ideal.eq_bot_of_under_eq_bot (R := R)
    ext r
    change f (algebraMap R T r) = 0 ↔ r = 0
    rw [f.commutes, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective R B)]
  obtain ⟨a', ha⟩ := hs (show a ∈ ({a, x, z} : Set B) by simp)
  obtain ⟨x', hx⟩ := hs (show x ∈ ({a, x, z} : Set B) by simp)
  obtain ⟨z', hz'⟩ := hs (show z ∈ ({a, x, z} : Set B) by simp)
  have hd' : a' ^ p ∣ x' ^ p := ⟨z', hinj (by rw [map_mul, map_pow, map_pow, hx, ha, hz', hz])⟩
  rw [← ha, ← hx]
  exact map_dvd f ((IsIntegrallyClosed.pow_dvd_pow_iff hp.ne_zero).mp hd')

end DirectSummandAux.Internal.RootTower
